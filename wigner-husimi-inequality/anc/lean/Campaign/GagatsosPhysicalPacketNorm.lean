import Campaign.GagatsosPhysicalPackets

/-! Finite-mass observables and normalization of the genuinely separated physical wavefunction. -/
noncomputable section
namespace GagatsosPhysicalPackets
open MeasureTheory Finset Filter Complex
open GagatsosPacketTransport
open scoped Topology RealInnerProductSpace
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {d:ℕ}

private theorem translated_int (h:V d→ℂ) (hi: Integrable h) (v:V d) :
    Integrable (fun x => h (x-v)) := by
  simpa only [sub_eq_add_neg,Function.comp_def] using
    ((measurePreserving_add_right volume (-v)).integrable_comp hi.1).2 hi

private theorem unscale_integrable {F : GagatsosProductPhase.Phase d→ℂ}
    (hi : Integrable (fun z:V d => F (physicalPoint z))) : Integrable F := by
  have h := (integrable_comp_smul_iff (volume : Measure (V d)) (fun z:V d=>F (coordinates d z)) spos.ne').mp hi
  exact ((coordinates_preserving d).integrable_comp_emb (coordinates d).measurableEmbedding).mp h

omit [LinearOrder ι] in
theorem wave_memLp (f : ι→GagatsosProductPhase.Position d→ℂ) (hf : ∀ i,MemLp (f i) 2)
    (a : ι→E d) (R:ℝ) : MemLp (translatedWave f a R) 2 := by
  apply memLp_finsetSum
  intro i _
  let v : GagatsosProductPhase.Position d := fun k => scale*(R*a i k)
  change MemLp (fun x:GagatsosProductPhase.Position d => f i (x-v)) 2
  simpa only [Function.comp_def,sub_eq_add_neg] using
    (hf i).comp_measurePreserving (measurePreserving_add_right volume (-v))

private theorem translate_coherent_int (f:E d→ℂ) (hc : Integrable (GagatsosPacketAssembly.overlap f))
    (a:E d) : Integrable (GagatsosPacketAssembly.overlap (fun x=>f (x-a))) := by
  have ts := translated_int _ hc (GagatsosPacketAssembly.pos a)
  have c : Continuous (fun z:V d => GagatsosOscillatoryPackets.cis (-Real.pi*⟪a,z.ofLp.2⟫)) :=
    (show Continuous GagatsosOscillatoryPackets.cis by unfold GagatsosOscillatoryPackets.cis; fun_prop).comp
      (continuous_const.mul (continuous_const.inner (WithLp.continuous_snd 2 (E d) (E d))))
  simp_rw [show GagatsosPacketAssembly.overlap (fun x=>f (x-a)) =
      fun z => GagatsosOscillatoryPackets.cis (-Real.pi*⟪a,z.ofLp.2⟫) *
        GagatsosPacketAssembly.overlap f (z-GagatsosPacketAssembly.pos a)
    from funext (GagatsosPacketAssembly.overlap_translate f a)]
  apply ts.norm.mono' (c.aestronglyMeasurable.mul ts.1)
  filter_upwards with z
  change ‖GagatsosOscillatoryPackets.cis _ * _‖ ≤ _
  rw [norm_mul,show ∀ t:ℝ,‖GagatsosOscillatoryPackets.cis t‖=1 from Complex.norm_exp_ofReal_mul_I,one_mul]

omit [LinearOrder ι] in
private theorem field_int (f:ι→E d→ℂ) (hf : ∀i,MemLp (f i) 2)
    (hc : ∀ i,Integrable (GagatsosPacketAssembly.overlap (f i))) (a:ι→E d) (R:ℝ) :
    Integrable (GagatsosPacketAssembly.overlap (GagatsosPacketAssembly.signal f a R)) := by
  let g (i:ι) (x:E d) := f i (x-R • a i)
  have hg (i:ι) : MemLp (g i) 2 := by
    simpa only [g,Function.comp_def,sub_eq_add_neg] using
      (hf i).comp_measurePreserving (measurePreserving_add_right volume (-(R • a i)))
  have eq (z : V d) : GagatsosPacketAssembly.overlap (GagatsosPacketAssembly.signal f a R) z =
      ∑i, GagatsosPacketAssembly.overlap (g i) z := by
    unfold GagatsosPacketAssembly.overlap GagatsosPacketAssembly.signal
    simp_rw [Finset.sum_mul]
    exact integral_finsetSum univ (fun i _ => (hg i).integrable_mul (WignerHusimi.window_memLp z.ofLp.1 z.ofLp.2))
  rw [funext eq]
  exact integrable_finsetSum univ (fun i _ => translate_coherent_int (f i) (hc i) (R • a i))

omit [LinearOrder ι] in
theorem coherent_wave_int (f:ι→GagatsosProductPhase.Position d→ℂ) (hf : ∀ i,MemLp (f i) 2)
    (hc : ∀i, Integrable (GagatsosProductPhase.coherent (f i))) (a:ι→E d) (R:ℝ) :
    Integrable (GagatsosProductPhase.coherent (translatedWave f a R)) := by
  apply unscale_integrable
  simp_rw [coherent_scaled]
  have eq : GagatsosPacketTransport.lift (translatedWave f a R)=GagatsosPacketAssembly.signal (fun i=>GagatsosPacketTransport.lift (f i)) a R := by
    funext z; unfold GagatsosPacketTransport.lift translatedWave GagatsosPacketAssembly.signal
    apply sum_congr rfl; intro i _
    congr 1; funext j
    change scale*z j-scale*(R*a i j)=scale*(z j-R*a i j)
    ring
  rw [eq]
  exact (field_int _ (fun i=>lift_memLp (hf i)) (fun i=>coherent_integrable _ (hc i)) a R).const_mul _

omit [LinearOrder ι] in
private theorem shift_wave_lift (f:ι→GagatsosProductPhase.Position d→ℂ) (a:ι→E d) (R:ℝ) :
    GagatsosPacketTransport.lift (translatedWave f a R)=
      GagatsosPacketAssembly.signal (fun i=>GagatsosPacketTransport.lift (f i)) a R := by
  funext z; unfold GagatsosPacketTransport.lift translatedWave GagatsosPacketAssembly.signal
  apply sum_congr rfl; intro i _
  congr 1; funext j
  change scale*z j-scale*(R*a i j)=scale*(z j-R*a i j)
  ring

omit [LinearOrder ι] in
theorem wigner_wave_int (f:ι→GagatsosProductPhase.Position d→ℂ) (hf : ∀ i,MemLp (f i) 2)
    (hc : ∀i j, Integrable (GagatsosProductPhase.cross (f i) (f j))) (a:ι→E d) (R:ℝ) :
    Integrable (GagatsosProductPhase.wigner (translatedWave f a R)) := by
  apply unscale_integrable
  unfold GagatsosProductPhase.wigner
  simp_rw [cross_scaled,shift_wave_lift]
  apply Integrable.const_mul
  let b (i:ι) := GagatsosPacketTransport.lift (f i)
  let g (i:ι) (x:E d) := b i (x-R • a i)
  have hg (i:ι) : MemLp (g i) 2 := by
    simpa only [g,b,Function.comp_def,sub_eq_add_neg] using
      (lift_memLp (hf i)).comp_measurePreserving (measurePreserving_add_right volume (-(R • a i)))
  have intC (i j:ι) : Integrable (GagatsosPacketAssembly.crossField (g i) (g j)) := by
    let v := R • GagatsosPacketAssembly.dir (a i) (a j)
    let m := R • GagatsosPacketAssembly.mid (a i) (a j)
    have h := translated_int _ (GagatsosPacketAssembly.cis_mod_integrable (cross_integrable _ _ (hc i j)) v) m
    have eq : GagatsosPacketAssembly.crossField (g i) (g j) = fun z =>
        GagatsosPacketAssembly.crossField (b i) (b j) (z-m) *
          GagatsosOscillatoryPackets.cis (-2*Real.pi*inner ℝ (z-m) v) := funext
            (GagatsosPacketAssembly.cross_moved (b i) (b j) (a i) (a j) R)
    rwa [eq]
  have sum (z:V d) : GagatsosPacketAssembly.crossField (GagatsosPacketAssembly.signal b a R)
         (GagatsosPacketAssembly.signal b a R) z = ∑i,∑j, GagatsosPacketAssembly.crossField (g i) (g j) z :=
    GagatsosPacketAssembly.finite_cross g hg z.ofLp.1 z.ofLp.2
  change Integrable (GagatsosPacketAssembly.crossField (GagatsosPacketAssembly.signal b a R)
         (GagatsosPacketAssembly.signal b a R))
  rw [funext sum]
  exact integrable_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => intC i j))

/-- Normalization of an arbitrary physical state. -/
def normalized {d:ℕ} (f:GagatsosProductPhase.Position d→ℂ) (x:GagatsosProductPhase.Position d) :=
  ((Real.sqrt (∫ y, ‖f y‖^2))⁻¹:ℝ)*f x

private theorem lift_zero {f:GagatsosProductPhase.Position d→ℂ} (hf : f =ᵐ[volume] 0) :
    GagatsosPacketTransport.lift f =ᵐ[volume] 0 := by
  have h : (fun x:E d => f x.ofLp) =ᵐ[volume] 0 := (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae hf
  exact (Measure.quasiMeasurePreserving_smul (volume : Measure (E d)) spos.ne').ae h

private theorem energy_pos (f:GagatsosProductPhase.Position d→ℂ) (hf:MemLp f 2)
    (hw:GagatsosProductPhase.area f<∫z,‖GagatsosProductPhase.wigner f z‖) : 0<∫x,‖f x‖^2 := by
  refine lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) ?_
  intro he
  have az := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg ‖f x‖)
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)).mp he.symm
  have af : f =ᵐ[volume] 0 := by
    filter_upwards [az] with x hx
    change ‖f x‖^2=0 at hx
    simpa using hx
  have z (u:V d) : GagatsosPacketAssembly.crossField (GagatsosPacketTransport.lift f) (GagatsosPacketTransport.lift f) u = 0 := by
    change WignerHusimi.wigner _ _ _=0
    rw [WignerHusimi.wigner_congr_ae (lift_zero af)]
    simp [WignerHusimi.wigner,Real.fourier_eq']
  unfold GagatsosProductPhase.wigner at hw
  rw [cross_L1] at hw
  simp_rw [z,norm_zero,integral_zero,mul_zero] at hw
  exact (not_lt_of_ge (by unfold GagatsosProductPhase.area; positivity)) hw

/-- A strict violation persists after L² normalization; both physical functionals
in the result are genuine finite integrals. -/
theorem normalize_violation (f : GagatsosProductPhase.Position d→ℂ) (hf:MemLp f 2)
    (hw : Integrable (GagatsosProductPhase.wigner f))
    (ho : Integrable (GagatsosProductPhase.coherent f))
    (gap : GagatsosProductPhase.area f < ∫ z, ‖GagatsosProductPhase.wigner f z‖) :
    let g := normalized f
    MemLp g 2 ∧ (∫x, ‖g x‖^2)=1 ∧ Integrable (fun z=>‖GagatsosProductPhase.wigner g z‖) ∧
      Integrable (fun z=>Real.sqrt (GagatsosProductPhase.Q g z)) ∧
      GagatsosProductPhase.area g < ∫z,‖GagatsosProductPhase.wigner g z‖ := by
  let e := ∫x, ‖f x‖^2
  let c := (Real.sqrt e)⁻¹
  have hE : 0<e := energy_pos f hf gap
  have hC : 0<c := inv_pos.mpr (Real.sqrt_pos.mpr hE)
  dsimp only
  change MemLp (fun x => (c:ℂ)*f x) 2 ∧ _
  refine ⟨hf.const_mul _,?_,?_,?_,?_⟩
  · change (∫x, ‖(c:ℂ)*f x‖^2)=1
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,integral_const_mul,sq_abs]
    change ((Real.sqrt e)⁻¹)^2*e=1
    rw [inv_pow,Real.sq_sqrt hE.le,inv_mul_cancel₀ hE.ne']
  · change Integrable (fun z=>‖GagatsosProductPhase.wigner (fun x=>(c:ℂ)*f x) z‖)
    simp_rw [GagatsosProductPhase.cross_scale,norm_mul]
    exact hw.norm.const_mul _
  · change Integrable (fun z=>Real.sqrt (GagatsosProductPhase.Q (fun x=>(c:ℂ)*f x) z))
    simp_rw [GagatsosProductPhase.Q,Real.sqrt_sq (norm_nonneg _),GagatsosProductPhase.coherent_scale,norm_mul]
    exact ho.norm.const_mul _
  · change GagatsosProductPhase.area (fun x=>(c:ℂ)*f x) <
      ∫z,‖GagatsosProductPhase.wigner (fun x=>(c:ℂ)*f x) z‖
    simp_rw [GagatsosProductPhase.cross_scale,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,integral_const_mul,GagatsosProductPhase.area_scale]
    exact mul_lt_mul_of_pos_left gap (sq_pos_of_pos hC)

/-- Every sufficiently large finite separation gives a normalized physical violation. -/
theorem eventual_normalized_gap (f : ι→GagatsosProductPhase.Position d→ℂ) (a : ι→E d)
    (hf : ∀ i,MemLp (f i) 2)
    (hc : ∀ i j,Integrable (GagatsosProductPhase.cross (f i) (f j)))
    (ho : ∀ i,Integrable (GagatsosProductPhase.coherent (f i)))
    (ha : Function.Injective a) (δ ε : ℝ) (hδ : 0<δ) (hε : 0<ε)
    (sep : ∀ u v : GagatsosPacketAssembly.Pair ι, u≠v → 2*δ ≤
      dist (GagatsosPacketAssembly.mid (a u.1.1) (a u.1.2)) (GagatsosPacketAssembly.mid (a v.1.1) (a v.1.2)))
    (sp : ∀i j, i≠j → 2*ε ≤ dist (GagatsosPacketAssembly.pos (a i)) (GagatsosPacketAssembly.pos (a j)))
    (gap : (∑ i,∫z:GagatsosProductPhase.Phase d, ‖GagatsosProductPhase.coherent (f i) z‖)^2/(8*Real.pi)^d <
      ∑u:GagatsosPacketAssembly.Pair ι,pairMass f u) :
    ∀ᶠ R : ℝ in atTop, let g := normalized (translatedWave f a R)
      MemLp g 2 ∧ (∫x, ‖g x‖^2)=1 ∧ Integrable (fun z=>‖GagatsosProductPhase.wigner g z‖) ∧
        Integrable (fun z=>Real.sqrt (GagatsosProductPhase.Q g z)) ∧
        GagatsosProductPhase.area g < ∫z,‖GagatsosProductPhase.wigner g z‖ := by
  filter_upwards [eventual_gap f a hf hc ho ha δ ε hδ hε sep sp gap] with R hr
  exact normalize_violation _ (wave_memLp f hf a R) (wigner_wave_int f hf hc a R)
    (coherent_wave_int f hf ho a R) hr

end GagatsosPhysicalPackets
