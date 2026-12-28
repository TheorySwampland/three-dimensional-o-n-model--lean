module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Tail
import Mathlib.Tactic.Ring

/-!
# One crossing after a fixed exterior observation

Sum over the unfixed signs before integrating their squared amplitudes.
The price of the connection is bounded by the opposite-pin loss. A
closed exterior edge contributes only a decreasing amplitude factor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK

open Critical.AxialComparison Uncolored.Tail
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open scoped unitInterval
open Classical

open MeasureTheory Construction.WallGate.Angle

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {x y : E → V} {J K L : E → ℝ} {M S T : Finset V} {C : ℝ} {d : E → Bool}

/-- Sum the tested interior bonds at fixed amplitudes and first signs,
keeping the second coordinate unobserved. -/
def read (x y : E → V) (J K L : E → ℝ) (d : E → Bool) (P : (E → Bool) → Prop)
    (u : V → I) (c : V → Bool) : ℝ :=
  signPartition x y J (otherBlock u) * weight x y L u c d *
    ∑ b, if P b then weight x y K u c b else 0

theorem continuous_read (x y : E → V) (J K L : E → ℝ) (d : E → Bool)
    (P : (E → Bool) → Prop) (c : V → Bool) :
    Continuous fun u => read x y J K L d P u c := by
  have hs := ((continuous_sign_numerator x y J 0).comp continuous_otherBlock).mul
    (continuous_weight x y L c d)
  refine hs.mul (continuous_finsetSum _ fun b _ => ?_)
  by_cases hb : P b
  · simp only [ite_eq_left hb]
    exact continuous_weight _ _ _ _ _
  · simp only [ite_eq_right hb]
    exact continuous_const

theorem Sealed.sum_read (h : Sealed x y L M d) (P : (E → Bool) → Prop)
    (a u : V → I) (τ : V → Bool) :
    (∑ c, read x y J K L d P (put M a u) (signPut M τ c)) =
      signPartition x y J (otherBlock (put M a u)) *
        (fixed x y L d a τ * damping x y L M d a u) *
        ∑ b, if P b then mass x y K M (put M a u) τ b else 0 := by
  simp only [read, h.weight_eq, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => by by_cases hb : P b <;> simp [hb, mass]

theorem Sealed.unconstrained (h : Sealed x y L M d) (a u : V → I) (τ : V → Bool) :
    (∑ c, read x y J K L d (fun _ => True) (put M a u) (signPut M τ c)) =
      fixed x y L d a τ * (signPartition x y J (otherBlock (put M a u)) *
        pinZ x y K M (put M a u) τ * damping x y L M d a u) := by
  rw [h.sum_read]
  simp only [ite_true, sum_mass]
  ring

theorem Sealed.le (h : Sealed x y L M d) (hk : 0 ≤ K) (hl : 0 ≤ L)
    {P : (E → Bool) → Prop} (hp : ∀ b, P b → blocked x y M T b)
    (a u : V → I) (τ : V → Bool) :
    (∑ c, read x y J K L d P (put M a u) (signPut M τ c)) ≤
      fixed x y L d a τ * (Uncolored.Tail.loss x y K M T (put M a u) *
        (signPartition x y J (otherBlock (put M a u)) * pinZ x y K M (put M a u) τ *
          damping x y L M d a u)) := by
  rw [h.sum_read]
  have hh : (∑ b, if P b then mass x y K M (put M a u) τ b else 0) ≤
      ∑ b, if blocked x y M T b then mass x y K M (put M a u) τ b else 0 := by
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : P b
    · rw [ite_eq_left hb, ite_eq_left (hp b hb)]
    · rw [ite_eq_right hb]
      exact ite_nonneg (mass_nonneg hk _) le_rfl
  exact (mul_le_mul_of_nonneg_left (hh.trans (blocked_le hk M T _ _))
    (mul_nonneg (signPartition_pos _ _ _ _).le
      (mul_nonneg (fixed_nonneg hl _ _ _) (damping_pos _ _ _ _ _ _ _).le))).trans_eq (by ring)

theorem Sealed.integral (h : Sealed x y L M d) (hk : 0 ≤ K) (hl : 0 ≤ L) (hkj : K ≤ J)
    (hms : Disjoint M S) (hmt : Disjoint M T) (hst : Disjoint S T)
    (he : ∀ e, K e ≠ 0 → x e ∈ M ∪ S ∪ T ∧ y e ∈ M ∪ S ∪ T)
    (hc : ∀ t : ℝ, 0 < t → cross x y K (pinField S t) (pinField T t) ≤ C)
    {P : (E → Bool) → Prop} (hp : ∀ b, P b → blocked x y M T b)
    (a : V → I) (τ : V → Bool) :
    (∫ u, ∑ c, read x y J K L d P (put M a u) (signPut M τ c)
      ∂Measure.pi fun _ => amplitudePrior) ≤
      2 * C * ∫ u, ∑ c, read x y J K L d (fun _ => True) (put M a u) (signPut M τ c)
        ∂Measure.pi fun _ => amplitudePrior := by
  let w := damping x y L M d a
  have hw : Continuous w := damping_continuous _ _ _ _ _ _
  have hq := integral_loss_le hk hkj hms hmt hst he hc a τ hw (damping_pos _ _ _ _ _ _)
    (damping_anti hl _ _ _)
  have h₁ := continuous_finsetSum Finset.univ fun c _ =>
    (continuous_read x y J K L d P (signPut M τ c)).comp (put_continuous M a)
  have h₂ := (((continuous_loss x y K M T).comp (put_continuous M a)).mul
    ((continuous_profile x y J K M a τ).mul hw)).const_mul (fixed x y L d a τ)
  simp_rw [h.unconstrained]
  rw [integral_const_mul, mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hq (fixed_nonneg hl _ _ _))
  rw [← integral_const_mul]
  exact integral_mono (h₁.integrable_of_hasCompactSupport (.of_compactSpace _))
    (h₂.integrable_of_hasCompactSupport (.of_compactSpace _)) (fun u => h.le hk hl hp a u τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Tail.FK
end
