import Campaign.GagatsosPacketAdditivity
import Campaign.GagatsosCrossMoyal
import Campaign.WignerNegativityL1
import Mathlib.Tactic.Module

/-! L¹ limits of the coherent and Wigner fields of a finite sum of actual translated states.
The fixed coefficients may be absorbed individually into the input wavefunctions. -/
noncomputable section
namespace GagatsosPacketAssembly
open MeasureTheory Complex Finset Filter WignerHusimi WignerPostselection
open GagatsosOscillatoryPackets GagatsosPacketAdditivity GagatsosPacketCovariance
open scoped RealInnerProductSpace Topology FourierTransform ComplexConjugate
variable {ι E : Type*} [Fintype ι] [LinearOrder ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev Phase (E : Type*) := WithLp 2 (E × E)
def signal (f : ι→E→ℂ) (a : ι→E) (R : ℝ) (x:E) := ∑i, f i (x-R • a i)
def overlap (f : E→ℂ) (z : Phase E) := ∫t:E, f t*window z.ofLp.1 z.ofLp.2 t
def crossField (f g : E→ℂ) (z : Phase E) := cross f g z.ofLp.1 z.ofLp.2
def pos (a : E) : Phase E := pack a 0
def freq (a : E) : Phase E := pack 0 a

private theorem cis_norm (t : ℝ) : ‖cis t‖=1 := Complex.norm_exp_ofReal_mul_I _
private theorem cis_cont : Continuous cis := by unfold cis; fun_prop

private theorem shift_mem {g:E→ℂ} (h : MemLp g 2) (z:E) : MemLp (fun x => g (x-z)) 2 := by
  simpa only [Function.comp_def,sub_eq_add_neg] using h.comp_measurePreserving (measurePreserving_add_right volume (-z))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem win_shift (a q p x:E) : window q p (x+a) =
    cis (-Real.pi*⟪a,p⟫) * window (q-a) p x := by
  unfold window cis
  rw [←Complex.exp_add,inner_add_left,show x+a-q=x-(q-a) by abel]
  congr 1; push_cast; ring

theorem overlap_translate (g:E→ℂ) (a:E) (z : Phase E) :
    overlap (fun x => g (x-a)) z = cis (-Real.pi*⟪a,z.ofLp.2⟫) * overlap g (z-pos a) := by
  rcases WithLp.toLp_surjective 2 z with ⟨⟨q,p⟩,rfl⟩
  unfold overlap
  rw [←integral_add_right_eq_self (fun t:E => g (t-a)*window q p t) a,←integral_const_mul]
  apply integral_congr_ae; filter_upwards with x
  change g (x+a-a)*window q p (x+a) = _*(g x*window (q-a) (p-0) x)
  rw [sub_zero,add_sub_cancel_right,win_shift]; ring

private theorem mod_int {K : Phase E→ℂ} (hi : Integrable K) (v:E) :
    Integrable (fun z : Phase E => cis (-Real.pi*⟪v,z.ofLp.2⟫)*K z) := by
  have c : Continuous (fun z : Phase E => cis (-Real.pi*⟪v,z.ofLp.2⟫)) :=
    cis_cont.comp (continuous_const.mul (continuous_const.inner (WithLp.continuous_snd 2 E E)))
  exact hi.norm.mono' (c.aestronglyMeasurable.mul hi.1) (ae_of_all _ fun z => by simp)

omit [LinearOrder ι] in
/-- Actual Gaussian-window overlap norms of a separated superposition are asymptotically additive. -/
theorem husimi_limit (f : ι→E→ℂ) (a : ι→E) (hf : ∀i,MemLp (f i) 2)
    (hO : ∀i,Integrable (overlap (f i))) (δ : ℝ) (hδ : 0<δ)
    (sep : ∀i j, i≠j → 2*δ ≤ dist (pos (a i)) (pos (a j))) :
    Tendsto (fun R:ℝ => ∫z:Phase E, ‖overlap (signal f a R) z‖)
      atTop (𝓝 (∑i,∫z:Phase E, ‖overlap (f i) z‖)) := by
  let H (R:ℝ) (i:ι) (z:Phase E) := cis (-Real.pi*⟪R • a i,z.ofLp.2⟫)*overlap (f i) z
  have hi (R:ℝ) (i:ι) : Integrable (H R i) := mod_int (hO i) _
  have hn (R:ℝ) (i:ι) (z:Phase E) : ‖H R i z‖ = ‖overlap (f i) z‖ := by simp [H]
  have sum (R:ℝ) (z:Phase E) : overlap (signal f a R) z = ∑i, H R i (z-R • pos (a i)) := by
    have eq := integral_finsetSum univ (fun i _ =>
      (shift_mem (hf i) (R • a i)).integrable_mul (window_memLp z.ofLp.1 z.ofLp.2))
    change (∫ t:E, (∑i, f i (t-R • a i))*window z.ofLp.1 z.ofLp.2 t) = _
    simp_rw [sum_mul]
    simp only [Pi.mul_apply] at eq
    rw [eq]
    apply sum_congr rfl; intro i _
    change overlap (fun x => f i (x-R • a i)) z=_
    rw [overlap_translate]
    have ez : pos (R • a i)=R • pos (a i) := by
      apply WithLp.ofLp_injective; change (R • a i,0)=(R • a i,R • (0:E)); simp
    rw [ez]
    have ep : (z-R • pos (a i)).ofLp.2=z.ofLp.2 := by
      change z.ofLp.2-R • (0:E)=z.ofLp.2; simp
    simp only [H,ep]
  have l := separated_mass (fun i=>pos (a i)) δ hδ sep H hi (fun i z => ‖overlap (f i) z‖)
    (fun i => (hO i).norm) (fun R i z => (hn R i z).le)
  simp_rw [hn,←sum] at l
  simpa using l.const_sub (∑i,∫z:Phase E, ‖overlap (f i) z‖)

abbrev Pair (ι : Type*) [LE ι] := {u : ι × ι // u.1 ≤ u.2}

theorem gather (S : ι→ι→ℝ) (symm : ∀i j,S i j=S j i) :
    (∑i,∑j,S i j) = ∑u : Pair ι, if u.1.1=u.1.2 then S u.1.1 u.1.2 else 2*S u.1.1 u.1.2 := by
  classical
  let V (i j : ι) := if i<j then S i j else 0
  let D (i j : ι) := if i=j then S i j else 0
  let A (u : ι × ι) := if u.1=u.2 then S u.1 u.2 else 2*S u.1 u.2
  have e (i j : ι) : S i j = V i j+V j i+D i j := by
    rcases lt_trichotomy i j with l|rfl|l
    · simp [V,D,l,not_lt.mpr l.le,l.ne]
    · simp [V,D]
    · simp [V,D,l,not_lt.mpr l.le,l.ne',symm i j]
  have t (i j : ι) : (if i≤j then A (i,j) else 0) = V i j+V i j+D i j := by
    rcases lt_trichotomy i j with l|rfl|l
    · simp [A,V,D,l,l.le,l.ne,two_mul]
    · simp [A,V,D]
    · simp [A,V,D,not_lt.mpr l.le,not_le.mpr l,l.ne']
  have fr := sum_subtype_eq_sum_filter (s:=univ) (p:=fun u : ι × ι => u.1≤u.2) A
  rw [subtype_univ,sum_filter,Fintype.sum_prod_type] at fr
  change _ = ∑u : Pair ι,A u.1
  rw [fr]; simp_rw [t,sum_add_distrib]
  calc
    _ = ∑i,∑j,(V i j+V j i+D i j) := by exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j
    _ = _ := by simp_rw [sum_add_distrib]; rw [sum_comm (f:=fun i j => V j i)]

private def K (f g:E→ℂ) (q p t:E) := cis (-2*Real.pi*⟪t,p⟫)*(f (q+t)*conj (g (q-t)))

private theorem intK (f g:E→ℂ) (q p:E) : cross f g q p=∫t:E,K f g q p t := by
  rw [cross,Real.fourier_eq']; rfl

private theorem iK (f g:E→ℂ) (hf:MemLp f 2) (hg:MemLp g 2) (q p:E) : Integrable (K f g q p) := by
  have a := (hf.comp_measurePreserving (measurePreserving_add_left volume q)).integrable_mul
    ((hg.comp_measurePreserving (volume.measurePreserving_sub_left q)).star)
  have c : Continuous (fun t:E => cis (-2*Real.pi*⟪t,p⟫)) := cis_cont.comp (by fun_prop)
  apply a.norm.mono' (c.aestronglyMeasurable.mul a.1)
  exact ae_of_all _ fun t => by simp

theorem cross_symm (f g:E→ℂ) (q p:E) : (cross f g q p).re=(cross g f q p).re := by
  have e : conj (cross f g q p) = cross g f q p := by
    rw [intK f g,intK g f,←integral_conj,←integral_neg_eq_self (K g f q p)]
    apply integral_congr_ae; filter_upwards with t
    simp only [K,map_mul,Complex.conj_conj,inner_neg_left,sub_neg_eq_add,←sub_eq_add_neg]
    have ec (r:ℝ) : conj (cis r)=cis (-r) := by
      unfold cis; rw [←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I]; congr 1; push_cast; ring
    rw [ec,show -(-2*Real.pi*⟪t,p⟫)=-2*Real.pi* -⟪t,p⟫ by ring]
    ring
  simpa using congrArg Complex.re e

omit [LinearOrder ι] in
set_option maxHeartbeats 650000 in
theorem finite_cross (f : ι→E→ℂ) (hf : ∀i,MemLp (f i) 2) (q p:E) :
    wigner (fun x:E => ∑i,f i x) q p = ∑i,∑j,cross (f i) (f j) q p := by
  change cross (fun x:E => ∑i, f i x) (fun x:E => ∑i,f i x) q p = _
  simp_rw [intK]
  have e (t:E) : K (fun x:E => ∑i,f i x) (fun x:E => ∑i,f i x) q p t =
      ∑i,∑j,K (f i) (f j) q p t := by
    simp only [K,map_sum,Finset.sum_mul,Finset.mul_sum]
    rw [sum_comm]
  simp_rw [e]
  rw [integral_finsetSum univ (fun i _ => integrable_finsetSum univ (fun j _ => iK _ _ (hf i) (hf j) q p))]
  exact sum_congr rfl fun i _ => integral_finsetSum univ (fun j _ => iK _ _ (hf i) (hf j) q p)

def mid (a b:E) : Phase E := pos ((1/2:ℝ) • (a+b))
def dir (a b:E) : Phase E := freq ((1/2:ℝ) • (a-b))

theorem cis_mod_integrable {T : Phase E→ℂ} (hi : Integrable T) (v : Phase E) :
    Integrable (fun z => T z*cis (-2*Real.pi*⟪z,v⟫)) := by
  have c : Continuous (fun z : Phase E => cis (-2*Real.pi*⟪z,v⟫)) :=
    cis_cont.comp (by fun_prop)
  exact hi.norm.mono' (hi.1.mul c.aestronglyMeasurable) (ae_of_all _ fun z => by simp)

theorem cross_moved (f g:E→ℂ) (a b:E) (R:ℝ) (z:Phase E) :
    crossField (fun x => f (x-R • a)) (fun x => g (x-R • b)) z =
      crossField f g (z-R • mid a b)*cis (-2*Real.pi*⟪z-R • mid a b,R • dir a b⟫) := by
  have qs : (z-R • mid a b).ofLp.1=z.ofLp.1-R • ((1/2:ℝ) • (a+b)) := rfl
  have ps : (z-R • mid a b).ofLp.2=z.ofLp.2 := by
    change z.ofLp.2-R • (0:E)=z.ofLp.2; simp
  have e : ⟪z-R • mid a b,R • dir a b⟫ =
      (1/2:ℝ)*⟪R • a-R • b,z.ofLp.2⟫ := by
    rw [real_inner_smul_right,WithLp.prod_inner_apply]
    change R*(⟪(z-R • mid a b).ofLp.1,0⟫+⟪(z-R • mid a b).ofLp.2,(1/2:ℝ) • (a-b)⟫)=_
    rw [inner_zero_right,zero_add,ps,real_inner_smul_right,←smul_sub,real_inner_smul_left,real_inner_comm]
    ring
  rw [crossField,cross_translate,crossField,qs,ps,e]
  rw [show (1/2:ℝ) • (R • a+R • b)=R • ((1/2:ℝ) • (a+b)) by module,
    show -2*Real.pi*((1/2:ℝ)*⟪R • a-R • b,z.ofLp.2⟫)=-Real.pi*⟪R • a-R • b,z.ofLp.2⟫ by ring,
    mul_comm]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem freq_escapes (v : Phase E) (hv : v≠0) :
    Tendsto (fun R:ℝ => R • v) atTop (cocompact (Phase E)) := by
  rw [←Metric.cobounded_eq_cocompact,←tendsto_norm_atTop_iff_cobounded]
  have lim : Tendsto (fun R : ℝ => R*‖v‖) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos (norm_pos_iff.mpr hv)).mpr tendsto_id
  apply Tendsto.congr' _ lim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
  simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]

/-- Actual cross-Wigner formula for the pair-indexed constituent of the final interference integral. -/
def atom (f : ι→E→ℂ) (a : ι→E) (R:ℝ) (u : Pair ι) (z : Phase E) : ℝ :=
  (if u.1.1=u.1.2 then 1 else 2) *
   ((crossField (f u.1.1) (f u.1.2) z)*cis (-2*Real.pi*⟪z,R • dir (a u.1.1) (a u.1.2)⟫)).re

private theorem wigner_signal (f : ι→E→ℂ) (a : ι→E) (hf : ∀i,MemLp (f i) 2) (R:ℝ) (z : Phase E) :
    (wigner (signal f a R) z.ofLp.1 z.ofLp.2).re =
      ∑u : Pair ι,atom f a R u (z-R • mid (a u.1.1) (a u.1.2)) := by
  let g (i : ι) (x:E) := f i (x-R • a i)
  let S (i j : ι) := (crossField (g i) (g j) z).re
  have sym (i j : ι) : S i j = S j i := cross_symm _ _ _ _
  have e := finite_cross g (fun i => shift_mem (hf i) _) z.ofLp.1 z.ofLp.2
  change (wigner (fun x:E => ∑i,g i x) _ _).re = _
  rw [e,Complex.re_sum]
  simp_rw [Complex.re_sum]
  change (∑i,∑j,S i j) = _
  rw [gather _ sym]
  apply sum_congr rfl
  intro u _
  simp only [S,g,cross_moved,atom]
  split <;> simp_all

/-- The diagonal mass and the mass 4/π of each off-diagonal conjugate pair. -/
def pairMass (f : ι→E→ℂ) (u:Pair ι) :=
  (if u.1.1=u.1.2 then 1 else 4/Real.pi) *
      ∫z:Phase E, ‖crossField (f u.1.1) (f u.1.2) z‖

private theorem real_diag (f:E→ℂ) (z:Phase E) :
    |(crossField f f z).re|=‖crossField f f z‖ := by
  have im : (crossField f f z).im=0 := wigner_im_zero f z.ofLp.1 z.ofLp.2
  have e : (((crossField f f z).re:ℝ):ℂ)=crossField f f z := by apply Complex.ext <;> simp [im]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using congrArg norm e

omit [Fintype ι] in
private theorem atom_limit (f : ι→E→ℂ) (a : ι→E) (ha : Function.Injective a)
    (hc : ∀ i j,Integrable (crossField (f i) (f j))) (u : Pair ι) :
    Tendsto (fun R:ℝ => ∫z:Phase E, ‖atom f a R u z‖) atTop (𝓝 (pairMass f u)) := by
  rcases u with ⟨⟨i,j⟩,hle⟩
  by_cases eq : i=j
  · subst j
    simp [atom,pairMass,dir,freq,pack,cis,Real.norm_eq_abs,real_diag]
  · have hv : dir (a i) (a j) ≠0 := by
      intro hw; apply eq; apply ha
      have e := congrArg (fun z:Phase E => z.ofLp.2) hw
      change (1/2:ℝ) • (a i-a j) = 0 at e
      exact sub_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by norm_num))
    have lim := (modulated_real_mass (crossField (f i) (f j)) (hc i j)).comp
      (freq_escapes _ hv)
    have rr : (2:ℝ)*(2/Real.pi)=4/Real.pi := by ring
    simpa only [atom,pairMass,ite_eq_right eq,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),integral_const_mul,
      Function.comp_def,←mul_assoc,rr] using lim.const_mul 2

/-- L¹ norm of the genuine Wigner function of a finite superposition under macroscopic
spatial translations. The distances between its unordered midpoints are positive. -/
theorem wigner_limit (f : ι→E→ℂ) (a : ι→E) (hf : ∀i,MemLp (f i) 2)
    (hc : ∀ i j, Integrable (crossField (f i) (f j))) (ha : Function.Injective a)
    (δ : ℝ) (hδ : 0<δ)
    (sep : ∀ u v : Pair ι, u≠v → 2*δ ≤ dist (mid (a u.1.1) (a u.1.2)) (mid (a v.1.1) (a v.1.2))) :
    Tendsto (fun R:ℝ => ∫ z:Phase E, |(wigner (signal f a R) z.ofLp.1 z.ofLp.2).re|)
      atTop (𝓝 (∑u : Pair ι,pairMass f u)) := by
  let F (u : Pair ι) (z:Phase E) := 2*‖crossField (f u.1.1) (f u.1.2) z‖
  have fi (u : Pair ι) : Integrable (F u) := (hc u.1.1 u.1.2).norm.const_mul 2
  have hi (R:ℝ) (u:Pair ι) : Integrable (atom f a R u) :=
    (cis_mod_integrable (hc u.1.1 u.1.2) (R • dir (a u.1.1) (a u.1.2))).re.const_mul _
  have dom (R:ℝ) (u:Pair ι) (z:Phase E) : ‖atom f a R u z‖ ≤ F u z := by
    have bound := Complex.abs_re_le_norm
      (crossField (f u.1.1) (f u.1.2) z * cis (-2*Real.pi*⟪z,R • dir (a u.1.1) (a u.1.2)⟫))
    rw [norm_mul,cis_norm,mul_one] at bound
    simp only [atom,F,norm_mul,Real.norm_eq_abs]
    split
    · simp only [abs_one,one_mul]
      linarith only [bound,norm_nonneg (crossField (f u.1.1) (f u.1.2) z)]
    · rw [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_left bound (by norm_num)
  have d := separated_mass (fun u : Pair ι => mid (a u.1.1) (a u.1.2)) δ hδ sep
    (atom f a) hi F fi dom
  have lim := tendsto_finsetSum univ (fun u _ => atom_limit f a ha hc u)
  have er (R:ℝ) (z:Phase E) : ‖∑u:Pair ι,atom f a R u (z-R • mid (a u.1.1) (a u.1.2))‖ =
        |(wigner (signal f a R) z.ofLp.1 z.ofLp.2).re| := by
    rw [←wigner_signal f a hf,Real.norm_eq_abs]
  simp_rw [er] at d
  simpa using lim.sub d

/-- A strict gap in the finite packet masses gives violations at every sufficiently
large finite separation, with the source wavefunction on both sides. -/
theorem eventual_gap (f : ι→E→ℂ) (a : ι→E) (hf : ∀i,MemLp (f i) 2)
    (hc : ∀ i j,Integrable (crossField (f i) (f j))) (ho : ∀i,Integrable (overlap (f i)))
    (ha : Function.Injective a) (δ ε : ℝ) (hδ : 0<δ) (hε : 0<ε)
    (sep : ∀ u v : Pair ι, u≠v → 2*δ ≤ dist (mid (a u.1.1) (a u.1.2)) (mid (a v.1.1) (a v.1.2)))
    (sp : ∀i j, i≠j → 2*ε ≤ dist (pos (a i)) (pos (a j))) (c : ℝ)
    (gap : c*(∑i,∫z:Phase E, ‖overlap (f i) z‖)^2 < ∑u : Pair ι,pairMass f u) :
    ∀ᶠ R : ℝ in atTop, c*(∫z:Phase E, ‖overlap (signal f a R) z‖)^2 <
       ∫z:Phase E, |(wigner (signal f a R) z.ofLp.1 z.ofLp.2).re| :=
  Filter.Tendsto.eventually_lt (((husimi_limit f a hf ho ε hε sp).pow 2).const_mul c)
    (wigner_limit f a hf hc ha δ hδ sep) gap

end GagatsosPacketAssembly
