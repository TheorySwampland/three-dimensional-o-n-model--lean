module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Radial.Positive

/-! The finite graph with an orthogonal background, read on the polynomial algebra
of the spins. The first Griffiths inequality applies to all coordinates together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open LeeYang MvPolynomial
open FixedCenter.Large.Projection
open FixedCenter.Large.Radial (Positive positive_X positive_C total_nonneg)
open ExternalField.Decay (graphAction continuous_graphAction)
open Stiffness.Slab (profile)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {u v : E → V} {J : E → ℝ} {w : V → Fin N → ℝ} {f g : V → ℝ} {i j k : Fin N}

/-- The polynomial linear statistic along one axis. -/
def leg (i : Fin N) (f : V → ℝ) : Poly V N := ∑ x, C (f x) * X (x, i)

theorem ev_leg (i : Fin N) (f : V → ℝ) (σ : V → Spin N) :
    ev (leg i f) σ = projection f i σ := by simp [leg, projection]

theorem leg_add (i : Fin N) (f g : V → ℝ) : leg i (f + g) = leg i f + leg i g := by
  simp [leg, add_mul, Finset.sum_add_distrib]

theorem leg_sub (i : Fin N) (f g : V → ℝ) : leg i (f - g) = leg i f - leg i g := by
  simp [leg, sub_mul, Finset.sum_sub_distrib]

theorem leg_smul (i : Fin N) (r : ℝ) (f : V → ℝ) : leg i (r • f) = C r * leg i f := by
  simp [leg, Finset.mul_sum, mul_assoc]

theorem leg_single [DecidableEq V] (i : Fin N) (x : V) :
    leg i (Pi.single x 1) = X (x,i) := by simp [leg, Pi.single_apply, ite_mul]

theorem positive_leg (i : Fin N) (hf : 0 ≤ f) : Positive (leg i f) :=
  Positive.sum fun x _ => (positive_C (hf x)).mul (positive_X _)

/-- Normalized expectation, as a linear functional on polynomial readings. -/
def expect (u v : E → V) (J : E → ℝ) (w : V → Fin N → ℝ) : Poly V N →ₗ[ℝ] ℝ where
  toFun p := mean (graphAction u v J w 0) (ev p)
  map_add' p q := by
    simp only [funext (ev_add p q)]
    exact LayerBridge.Capacity.mean_add _ (continuous_ev _) (continuous_ev _)
      (continuous_graphAction ..)
  map_smul' c p := by
    simp only [funext (ev_smul c p), RingHom.id_apply, smul_eq_mul]
    exact LayerBridge.Capacity.mean_const_mul _ _ _

theorem expect_apply (p : Poly V N) :
    expect u v J w p = mean (graphAction u v J w 0) (ev p) := rfl

theorem expect_C_mul (c : ℝ) (p : Poly V N) :
    expect u v J w (C c * p) = c * expect u v J w p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem expect_nonneg (hJ : ∀ e, 0 ≤ J e) (hw : 0 ≤ w) {p : Poly V N} (hp : Positive p) :
    0 ≤ expect u v J w p := by
  let S : Poly V N := (∑ e, C (J e) * ∑ c, X (u e,c) * X (v e,c)) +
    ∑ x, ∑ c, C (w x c) * X (x,c)
  have hS : Positive S := (Positive.sum fun e _ => (positive_C (hJ e)).mul
    (Positive.sum fun _ _ => (positive_X _).mul (positive_X _))).add
    (Positive.sum fun x _ => Positive.sum fun c _ => (positive_C (hw x c)).mul (positive_X _))
  have he : graphAction u v J w 0 = ev S := by
    funext σ
    simp only [graphAction, LayerBridge.Capacity.exchange, S, ev_add, ev_sum, ev_mul, ev_C, ev_X,
      Pi.zero_apply, zero_mul, sub_zero, PiLp.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·)
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  rw [expect_apply, he, mean]
  exact div_nonneg (total_nonneg hS hp) (LeeYang.partition_pos (continuous_ev S)).le

variable [DecidableEq V] {D : ℝ} (A : Frame N V E D)

omit [Fintype V] in
theorem site_nonneg (hf : 0 ≤ f) : 0 ≤ A.w + profile A.i f := by
  have hw : 0 ≤ A.w := by
    rcases A.background with h | ⟨l, a, _, _, _, _, ha, _, h⟩
    · exact h.ge
    · rw [h]
      exact fun _ _ => ite_nonneg ha le_rfl
  exact add_nonneg hw fun x _ => ite_nonneg (hf x) le_rfl

/-- Polynomial readings in the frame of the two rotations. -/
abbrev read (A : Frame N V E D) (f : V → ℝ) : Poly V N →ₗ[ℝ] ℝ :=
  expect A.u A.v A.J (A.w + profile A.i f)

theorem read_apply (f : V → ℝ) (p : Poly V N) :
    read A f p = mean (A.action f) (ev p) := rfl

theorem read_nonneg (hf : 0 ≤ f) {p : Poly V N} (hp : Positive p) :
    0 ≤ read A f p := expect_nonneg A.ferro (site_nonneg A hf) hp

theorem read_T (f : V → ℝ) (x y : V) :
    read A f (X (x,A.j) * X (y,A.j)) = A.T f x y := by
  rw [read_apply, Frame.T]
  exact congrArg _ (funext fun σ => by simp)

theorem read_m (f : V → ℝ) (x : V) : read A f (X (x,A.i)) = A.m f x := by
  rw [read_apply, Frame.m]
  exact congrArg _ (funext fun σ => by simp)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
