import Campaign.WignerMultiFourierRotation
import Campaign.WignerMultiDecay
import Campaign.WignerMultiFourierLines

/-! A finite-dimensional pure L² Wigner distribution whose negative set
is bounded has nonzero values in every affine halfspace. -/
noncomputable section
open MeasureTheory Set Filter Complex
open scoped Topology RealInnerProductSpace FourierTransform ComplexOrder
namespace WignerMultiHalfspace
open WignerHusimi WignerLogTail

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [Nontrivial E] in
private theorem correlation_decay {f : E → ℂ} {M d : ℝ} (hM : 0≤M) (hd : 0<d)
    (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*‖t‖)) (q t : E) :
    ‖correlation f q t‖ ≤ M^2*Real.exp (-(2*d)*‖t‖) := by
  have hh : 2*‖t‖ ≤ ‖q+t‖+‖q-t‖ := by
    have h := norm_sub_le (q+t) (q-t)
    rw [show q+t-(q-t)=(2:ℝ) • t by rw [two_smul]; abel, norm_smul] at h
    simpa using h
  rw [correlation,norm_mul,norm_star]
  calc
    _ ≤ (M*Real.exp (-d*‖q+t‖))*(M*Real.exp (-d*‖q-t‖)) :=
      mul_le_mul (bd _) (bd _) (norm_nonneg _) (mul_nonneg hM (Real.exp_pos _).le)
    _ = M^2*Real.exp (-d*(‖q+t‖+‖q-t‖)) := by rw [mul_add,Real.exp_add]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg M)
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hh hd.le]

/-- The Wigner integral is jointly continuous for the decaying
representative. The domination is independent of both q and p. -/
theorem continuous_wigner_of_exp {f : E → ℂ} (hf : Continuous f) {M d : ℝ}
    (hM : 0≤M) (hd : 0<d) (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*‖t‖)) :
    Continuous (fun z : E×E => wigner f z.1 z.2) := by
  let G := fun (z : E×E) (t : E) => phase t z.2 * correlation f z.1 t
  have eq (z : E×E) : wigner f z.1 z.2 = ∫ t : E, G z t :=
    Real.fourier_eq' _ _
  simp_rw [eq]
  apply continuous_of_dominated (bound := fun t : E => M^2*Real.exp (-(2*d)*‖t‖))
  · intro z; dsimp [G,phase,correlation]; fun_prop
  · intro z
    filter_upwards with t
    dsimp only [G,phase]; rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
    exact correlation_decay hM hd bd _ _
  · exact (WignerMultiFourierLines.norm_exp_integrable (E:=E) (by positivity : 0<2*d)).const_mul _
  · filter_upwards with t; dsimp [G,phase,correlation]; fun_prop

theorem continuous_wigner_of_bounded_negativity (f : E → ℂ) (h₂ : MemLp f 2)
    (hb : Bornology.IsBounded {z : E×E | (wigner f z.1 z.2).re < 0}) :
    Continuous (fun z : E×E => wigner f z.1 z.2) := by
  obtain ⟨g,M,d,hg,hfg,hM,hd,hbd⟩ := WignerMultiDecay.exponential_representative f h₂ hb
  simpa only [wigner_congr_ae hfg] using continuous_wigner_of_exp hg hM hd hbd

/-- If the frequency component of the normal is nonzero, each Wigner
frequency slice is analytic along a line that crosses the boundary. -/
theorem nonzero_oblique {f : E → ℂ} (hf : Continuous f) (h₂ : MemLp f 2)
    (hn : ¬ f =ᵐ[volume] 0) {M d : ℝ} (hM : 0≤M) (hd : 0<d)
    (bd : ∀ t, ‖f t‖ ≤ M*Real.exp (-d*‖t‖)) (u v : E) (R : ℝ) (hv : v ≠ 0) :
    ∃ q p : E, R < ⟪u,q⟫ + ⟪v,p⟫ ∧ wigner f q p ≠ 0 := by
  by_contra! hall
  let e : E := ‖v‖⁻¹ • v
  have hvpos := norm_pos_iff.mpr hv
  have he : ‖e‖=1 := by simp [e,norm_smul,hv]
  have hvinner : ⟪v,e⟫ = ‖v‖ := by
    dsimp only [e]
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
    field_simp
  have hf0 : f = 0 := by
    funext q
    have hc : Continuous (correlation f q) := by unfold correlation; fun_prop
    have zero : 𝓕 (correlation f q) = 0 := by
      funext p
      let y := (R-⟪u,q⟫-⟪v,p⟫+1)/‖v‖
      have hy : R < ⟪u,q⟫+⟪v,p+y • e⟫ := by
        rw [inner_add_right,real_inner_smul_right,hvinner]
        dsimp [y]
        rw [div_mul_cancel₀ _ hvpos.ne']
        linarith
      have openRay : ∀ᶠ s : ℝ in 𝓝 y, R < ⟪u,q⟫+⟪v,p+s • e⟫ :=
        (isOpen_lt continuous_const (by fun_prop)).mem_nhds hy
      have ha (s : ℝ) := WignerMultiFourierLines.fourier_line_analytic hc.measurable
        (sq_nonneg M) (mul_pos two_pos hd) (correlation_decay hM hd bd q) p e he.le s
      have eq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
        (fun s (_ : s ∈ Set.univ) => ha s) (fun (_ : ℝ) _ => (analyticAt_const (v := (0:ℂ))))
        isPreconnected_univ (mem_univ y) (openRay.mono fun s hs => hall q (p+s • e) hs)
      simpa using eq (mem_univ (0:ℝ))
    have hi : Integrable (𝓕 (correlation f q)) := by rw [zero]; exact integrable_zero _ _ _
    have inv := (correlation_integrable f h₂ q).fourierInv_fourier_eq hi (hc.continuousAt (x:=0))
    change 𝓕⁻ (𝓕 (correlation f q)) 0 = _ at inv
    rw [zero,Real.fourierInv_eq'] at inv
    simpa using inv
  exact hn (Filter.EventuallyEq.of_eq hf0)

theorem bounded_oblique (f : E → ℂ) (h₂ : MemLp f 2) (hn : ¬ f =ᵐ[volume] 0)
    (hb : Bornology.IsBounded {z : E×E | (wigner f z.1 z.2).re < 0})
    (u v : E) (R : ℝ) (hv : v ≠ 0) :
    ∃ q p : E, R < ⟪u,q⟫ + ⟪v,p⟫ ∧ wigner f q p ≠ 0 := by
  obtain ⟨g,M,d,hg,hfg,hM,hd,hbd⟩ := WignerMultiDecay.exponential_representative f h₂ hb
  obtain ⟨q,p,h,hg0⟩ := nonzero_oblique hg (h₂.ae_eq hfg) (fun h => hn (hfg.trans h))
    hM hd hbd u v R hv
  exact ⟨q,p,h,fun bad => hg0 ((wigner_congr_ae hfg q p).symm.trans bad)⟩

/-- In every direction on phase space there are nonzero Wigner values
arbitrarily far out in that direction. -/
theorem nonzero_in_every_halfspace (f : E → ℂ) (h₂ : MemLp f 2)
    (hn : ¬ f =ᵐ[volume] 0)
    (hb : Bornology.IsBounded {z : E×E | (wigner f z.1 z.2).re < 0}) :
    ∀ (u v : E) (R : ℝ), (u ≠ 0 ∨ v ≠ 0) →
      ∃ q p : E, R < ⟪u,q⟫+⟪v,p⟫ ∧ wigner f q p ≠ 0 := by
  intro u v R huv
  by_cases hv : v = 0
  · subst v
    have hu : u ≠ 0 := huv.resolve_right (by simp)
    let g : Lp (α := E) ℂ 2 := 𝓕 (h₂.toLp f)
    have gn : ¬ (fun t : E => g t) =ᵐ[volume] 0 := by
      intro he
      have gz : g = 0 := Lp.ext (he.trans (Lp.coeFn_zero ℂ 2 volume).symm)
      have fz : h₂.toLp f = 0 :=
        (Lp.fourierTransformₗᵢ E ℂ).injective (gz.trans (map_zero _).symm)
      exact hn (h₂.coeFn_toLp.symm.trans (fz ▸ Lp.coeFn_zero ℂ 2 volume))
    have hg := WignerMultiFourierRotation.bounded_negative_fourier h₂ hb
    have hn' : ((-1/2:ℝ) • u) ≠ 0 := smul_ne_zero (by norm_num) hu
    obtain ⟨q,p,hs,hw⟩ := bounded_oblique (fun x => g x) (Lp.memLp g) gn hg 0
      ((-1/2:ℝ) • u) R hn'
    refine ⟨(-1/2:ℝ) • p,(2:ℝ) • q,?_,?_⟩
    · simpa [real_inner_smul_right,real_inner_smul_left] using hs
    · simpa only [g,WignerMultiFourierRotation.wigner_fourier_rep h₂] using hw
  · exact bounded_oblique f h₂ hn hb u v R hv

theorem real_nonzero_in_every_halfspace (f : E → ℂ) (h₂ : MemLp f 2)
    (hn : ¬ f =ᵐ[volume] 0)
    (hb : Bornology.IsBounded {z : E×E | (wigner f z.1 z.2).re < 0}) :
    ∀ (u v : E) (R : ℝ), (u ≠ 0 ∨ v ≠ 0) →
      ∃ q p : E, R < ⟪u,q⟫+⟪v,p⟫ ∧ (wigner f q p).re ≠ 0 := by
  intro u v R h
  obtain ⟨q,p,h,hw⟩ := nonzero_in_every_halfspace f h₂ hn hb u v R h
  exact ⟨q,p,h,fun hr => hw (Complex.ext hr (wigner_im_zero f q p))⟩

end WignerMultiHalfspace
