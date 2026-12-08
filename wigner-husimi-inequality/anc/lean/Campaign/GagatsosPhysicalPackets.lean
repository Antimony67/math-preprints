import Campaign.GagatsosPacketTransport

/-! Finite translation counterexamples from a strict inequality among the actual
physical one-packet and two-packet integrals. -/
noncomputable section
namespace GagatsosPhysicalPackets
open MeasureTheory Finset Filter
open GagatsosPacketTransport
open scoped Topology
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {d : ℕ}

def translatedWave (f : ι→GagatsosProductPhase.Position d→ℂ) (a:ι→E d) (R:ℝ)
    (x:GagatsosProductPhase.Position d) : ℂ :=
  ∑ i, f i (fun k => x k-scale*(R*a i k))

omit [LinearOrder ι] in
private theorem lift_wave (f : ι→GagatsosProductPhase.Position d→ℂ) (a:ι→E d) (R:ℝ) :
    lift (translatedWave f a R)=GagatsosPacketAssembly.signal (fun i=>lift (f i)) a R := by
  funext x
  unfold lift translatedWave GagatsosPacketAssembly.signal
  apply sum_congr rfl; intro i _
  congr 1; funext k
  change scale*x k-scale*(R*a i k)=scale*(x k-R*a i k)
  ring

def pairMass (f : ι→GagatsosProductPhase.Position d→ℂ) (u:GagatsosPacketAssembly.Pair ι) : ℝ :=
  (if u.1.1=u.1.2 then 1 else 4/Real.pi)*
    ∫z:GagatsosProductPhase.Phase d, ‖GagatsosProductPhase.cross (f u.1.1) (f u.1.2) z‖

private theorem pairSum (f : ι→GagatsosProductPhase.Position d→ℂ) :
    (∑u:GagatsosPacketAssembly.Pair ι, pairMass f u)=scale^d*
      ∑u:GagatsosPacketAssembly.Pair ι, GagatsosPacketAssembly.pairMass (fun i=>lift (f i)) u := by
  rw [mul_sum]
  apply sum_congr rfl; intro u _
  unfold pairMass GagatsosPacketAssembly.pairMass
  rw [cross_L1]; ring

private theorem factor (d:ℕ) (x:ℝ) :
    ((scale^(d+d)*gain^d)*x)^2/(8*Real.pi)^d =
       scale^d*((1/16:ℝ)^d*x^2) := by
  have k : ((scale*scale*gain)^2)/(8*Real.pi) = scale/16 := by
    have e := Real.sq_sqrt (show 0≤2*Real.pi*Real.sqrt Real.pi by positivity)
    unfold gain
    rw [mul_pow,div_pow,e,←ssq,Real.sqrt_sq spos.le]
    change (scale*scale)^2*(scale^2/(2*scale^2*scale))/(8*scale^2) = scale/16
    field_simp [spos.ne']; ring
  have e : scale^d*((1/16:ℝ)^d*x^2)=(scale/16)^d*x^2 := by
    rw [←mul_assoc,←mul_pow]; congr 2; ring
  rw [e,←k,pow_add]
  simp only [div_eq_mul_inv,mul_pow,inv_pow]
  ring

omit [LinearOrder ι] in
private theorem coherentSum (f : ι→GagatsosProductPhase.Position d→ℂ) :
    (∑ i, ∫z:GagatsosProductPhase.Phase d, ‖GagatsosProductPhase.coherent (f i) z‖)^2/(8*Real.pi)^d =
      scale^d*((1/16:ℝ)^d*(∑i,∫z:V d,‖GagatsosPacketAssembly.overlap (lift (f i)) z‖)^2) := by
  simp_rw [coherent_L1,←mul_sum]
  exact factor _ _

/-- All observables in the gap and in the conclusion are the actual d-mode physical
Lebesgue integrals at ℏ=1. The packet centers are expressed in the unscaled chart. -/
theorem eventual_gap (f : ι→GagatsosProductPhase.Position d→ℂ) (a : ι→E d)
    (hf : ∀ i,MemLp (f i) 2)
    (hc : ∀ i j,Integrable (GagatsosProductPhase.cross (f i) (f j)))
    (ho : ∀ i,Integrable (GagatsosProductPhase.coherent (f i)))
    (ha : Function.Injective a) (δ ε : ℝ) (hδ : 0<δ) (hε : 0<ε)
    (sep : ∀ u v : GagatsosPacketAssembly.Pair ι, u≠v → 2*δ ≤
      dist (GagatsosPacketAssembly.mid (a u.1.1) (a u.1.2)) (GagatsosPacketAssembly.mid (a v.1.1) (a v.1.2)))
    (sp : ∀i j, i≠j → 2*ε ≤ dist (GagatsosPacketAssembly.pos (a i)) (GagatsosPacketAssembly.pos (a j)))
    (gap : (∑ i,∫z:GagatsosProductPhase.Phase d, ‖GagatsosProductPhase.coherent (f i) z‖)^2/(8*Real.pi)^d <
      ∑u:GagatsosPacketAssembly.Pair ι,pairMass f u) :
    ∀ᶠ R : ℝ in atTop, GagatsosProductPhase.area (translatedWave f a R) <
      ∫z:GagatsosProductPhase.Phase d, ‖GagatsosProductPhase.wigner (translatedWave f a R) z‖ := by
  rw [pairSum,coherentSum] at gap
  have s0 := pow_pos spos d
  have ev := GagatsosPacketAssembly.eventual_gap (fun i=>lift (f i)) a (fun i=>lift_memLp (hf i))
    (fun i j => cross_integrable _ _ (hc i j)) (fun i => coherent_integrable _ (ho i)) ha δ ε hδ hε sep sp
    ((1/16:ℝ)^d) ((mul_lt_mul_iff_right₀ s0).mp gap)
  filter_upwards [ev] with R hr
  unfold GagatsosProductPhase.wigner
  rw [cross_L1,area_transport,lift_wave]
  rw [show (scale/16)^d=scale^d*(1/16:ℝ)^d by rw [←mul_pow]; congr 1; ring,mul_assoc]
  apply mul_lt_mul_of_pos_left _ s0
  let ψ := GagatsosPacketAssembly.signal (fun i=>lift (f i)) a R
  have ab (z:V d) : ‖GagatsosPacketAssembly.crossField ψ ψ z‖ = |(WignerHusimi.wigner ψ z.ofLp.1 z.ofLp.2).re| := by
    let w := WignerHusimi.wigner ψ z.ofLp.1 z.ofLp.2
    change ‖w‖=|w.re|
    have im : w.im=0 := WignerHusimi.wigner_im_zero ψ z.ofLp.1 z.ofLp.2
    have e : (w.re:ℂ)=w := by apply Complex.ext <;> simp [im]
    simpa only [Complex.norm_real,Real.norm_eq_abs] using (congrArg norm e).symm
  change _ < ∫z:V d, ‖GagatsosPacketAssembly.crossField ψ ψ z‖
  simp_rw [ab]
  exact hr

end GagatsosPhysicalPackets
