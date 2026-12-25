module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction.Result

/-! The translates and cubic images of finitely many local observables, the
family to which continuity/prediction.md is applied in reconnect/prefix.md. Its
near price is the largest of the reflected squares in the six planes at one
distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory ProbabilityTheory QFTInfra QFTInfra.LatticeMaximalCorrelation
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Prediction (Family Cap Direction)

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  {ι : Type*} {T : ι → Configuration S → ℝ} {r d : ℕ} {M : ℝ}

/-- A choice of signs. -/
def Signed (ε : Fin 3 → ℤ) : Prop := ∀ k, ε k = 1 ∨ ε k = -1

theorem Signed.sq {ε : Fin 3 → ℤ} (h : Signed ε) (k : Fin 3) : ε k * ε k = 1 := by
  rcases h k with h | h <;> simp [h]

theorem Signed.mul {ε δ : Fin 3 → ℤ} (h : Signed ε) (g : Signed δ) (e : Equiv.Perm (Fin 3)) :
    Signed fun k => ε k * δ (e k) := by
  intro k
  rcases h k with h | h <;> rcases g (e k) with g | g <;> simp [h,g]

theorem motion_motion (e f : Equiv.Perm (Fin 3)) (ε δ : Fin 3 → ℤ) (x : Site) :
    motion e ε (motion f δ x) = motion (e.trans f) (fun k => ε k * δ (e k)) x := by
  funext k
  simp only [motion,Equiv.trans_apply]
  ring

/-- The observable read after a cubic motion. -/
def pull (e : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (F : Configuration S → ℝ) :
    Configuration S → ℝ := fun σ => F (σ ∘ motion e ε)

/-- All translates and cubic images of the observables `T c`. -/
def Orbit (T : ι → Configuration S → ℝ) (x : Site) (H : Configuration S → ℝ) : Prop :=
  ∃ c e ε, Signed ε ∧ H = LatticeMaximalCorrelation.shift x (pull e ε (T c))

theorem preserving_motion (hμ : IsReflectionPositiveState μ) (e : Equiv.Perm (Fin 3))
    {ε : Fin 3 → ℤ} (hε : Signed ε) :
    MeasurePreserving (fun σ : Configuration S => σ ∘ motion e ε) μ μ := hμ.cubic e ε hε

theorem dist_motion (e : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ} (hε : Signed ε) (x : Site) :
    dist (motion e ε x) 0 ≤ dist x 0 := by
  rw [dist_zero_right,dist_zero_right,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro k
  refine le_trans (le_of_eq ?_) (norm_le_pi_norm x (e k))
  rcases hε k with h | h <;> simp [motion,h]

theorem pull_local (hμ : IsReflectionPositiveState μ) {F : Configuration S → ℝ}
    (hF : IsLocalL2 μ (Metric.closedBall 0 r) F) (e : Equiv.Perm (Fin 3)) {ε : Fin 3 → ℤ}
    (hε : Signed ε) : IsLocalL2 μ (Metric.closedBall 0 r) (pull e ε F) := by
  refine (hF.pullback (preserving_motion hμ e hε)).mono ?_
  rintro _ ⟨x,hx,rfl⟩
  exact (dist_motion e hε x).trans hx

theorem mirror_affine (n : Normal) (k : ℤ) (x y : Site) :
    n.mirror k (x+y) = n.mirror k x + (y - n.ht y • n.v) := by
  simp only [Normal.mirror,map_add,sub_smul,add_smul]
  abel

/-- The linear part of a coordinate or diagonal mirror is a cubic motion. -/
theorem direction_motion {n : Normal} (hn : Direction n) : ∃ e ε, Signed ε ∧
    ∀ y : Site, y - n.ht y • n.v = motion e ε y := by
  cases hn with
  | coordinate i =>
    refine ⟨.refl _,fun k => if k = i then -1 else 1,fun k => by by_cases h : k = i <;> simp [h],
      fun y => ?_⟩
    funext k
    by_cases h : k = i
    · subst h; simp [motion]; ring
    · simp [motion,h]
  | diagonal i j hij =>
    refine ⟨Equiv.swap i j,fun k => if k = i ∨ k = j then -1 else 1,
      fun k => by by_cases h : k = i ∨ k = j <;> simp [h],fun y => ?_⟩
    funext k
    have hv : (Normal.diag i j hij 1 (.inl rfl)).v k = (Pi.single i 1 + Pi.single j 1 : Site) k := rfl
    have hh : (Normal.diag i j hij 1 (.inl rfl)).ht y = y i + 1 * y j := rfl
    rw [Pi.sub_apply,Pi.smul_apply,hv,hh]
    by_cases h : k = i
    · subst h; simp [motion,hij]
    by_cases h' : k = j
    · subst h'; simp [motion,hij.symm]
    · simp [motion,h,h',Equiv.swap_apply_of_ne_of_ne]

theorem orbit_family (hμ : IsReflectionPositiveState μ)
    (hT : ∀ c, IsLocalL2 μ (Metric.closedBall 0 r) (T c)) (hv : ∀ c, variance (T c) μ ≤ 1) :
    Family μ r (Orbit T) where
  reflection := hμ
  localize := by
    rintro x F ⟨c,e,ε,hε,rfl⟩
    have h := (pull_local hμ (hT c) e hε).pullback (hμ.stationary x)
    refine h.mono ?_
    rintro _ ⟨y,hy,rfl⟩
    simpa [Metric.mem_closedBall,dist_eq_norm] using hy
  bound := by
    rintro x F ⟨c,e,ε,hε,rfl⟩
    rw [var_shift hμ _ (pull_local hμ (hT c) e hε).memLp]
    refine le_trans (le_of_eq ?_) (hv c)
    exact (preserving_motion hμ e hε).variance_fun_comp (hT c).memLp.aemeasurable
  move := by
    rintro x F ⟨c,e,ε,hε,rfl⟩ a
    exact ⟨c,e,ε,hε,by rw [shift_shift,add_comm]⟩
  mirror := by
    rintro x F ⟨c,e,ε,hε,rfl⟩ n hn d
    obtain ⟨f,δ,hδ,hm⟩ := direction_motion hn
    refine ⟨c,f.trans e,fun k => δ k * ε (f k),hδ.mul hε f,?_⟩
    funext σ
    change T c _ = T c _
    congr 1
    funext y
    change σ (n.mirror d (x + motion e ε y)) =
      σ (n.mirror d x + motion (f.trans e) (fun k => δ k * ε (f k)) y)
    rw [mirror_affine,hm,motion_motion]

/-- The near price is read from the six coordinate planes. -/
theorem orbit_cap (hμ : IsReflectionPositiveState μ)
    (hT : ∀ c, MemLp (T c) 2 μ)
    (hM : ∀ c i, (Normal.axis i).reflectedCov μ d (T c) ≤ M ∧
      (Normal.axis i).reflectedCov μ (-(d:ℤ)) (T c) ≤ M) : Cap μ (Orbit T) d M := by
  rintro i F ⟨c,e,ε,hε,rfl⟩
  rw [shift_zero]
  have h1 := preserving_motion hμ e hε
  have h2 : (Normal.axis i).reflectedCov μ d (pull e ε (T c)) =
      (Normal.axis (e i)).reflectedCov μ (ε i * d) (T c) := by
    rw [Normal.reflectedCov,Normal.reflectedCov]
    have hp : MeasurePreserving (fun σ : Configuration S =>
        σ ∘ (Normal.axis (e i)).mirror (ε i * d)) μ μ := (Normal.axis (e i)).mirror_preserving hμ _
    refine Eq.trans ?_ (LatticeMaximalCorrelation.covariance_comp h1 (hT c)
      ((hT c).comp_measurePreserving hp))
    congr 1
    funext σ
    change T c _ = T c _
    congr 1
    funext y
    change σ ((Normal.axis i).mirror d (motion e ε y)) =
      σ (motion e ε ((Normal.axis (e i)).mirror (ε i * d) y))
    congr 1
    rw [Normal.axis_mirror,Normal.axis_mirror]
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [axisReflection,Function.update_self,motion]
      linear_combination -(d:ℤ) * hε.sq k
    · simp [axisReflection,Function.update_of_ne hk,motion,
        Function.update_of_ne fun h => hk (e.injective h)]
  rw [h2]
  rcases hε i with h | h
  · rw [h,one_mul]; exact (hM c _).1
  · rw [h,neg_one_mul]; exact (hM c _).2

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
