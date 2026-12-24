module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Rotation
public import ONModel3D.StatisticalMechanics.Prism.Spin
import Mathlib.Tactic.Ring

/-! Without surface fields the four columns have the free partition
functions of a prism, ising-ii/center.md, lines 20–27. The layers outside the
interval are independent and integrate to one -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder

open MeasureTheory Filter LeeYang PhaseDiagram
open LayerChain (face)
open LayerBridge.Capacity (exchange)
open scoped InnerProductSpace

variable {N : ℕ+} {k : Fin 3} {L : ℕ}


private abbrev plateLayer (k : Fin 3) (L : ℕ) (β : ℝ) (i : Fin N) (p r : ℕ) (l : ℕ) :
    C(Plate k L → Spin N, ℝ) := layerWeight (left (k := k) (L := L)) right β i p r 0 0 0 0 l

private theorem layer_inside {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) {p r l : ℕ} (h1 : p ≤ l) (h2 : l ≤ r)
    (x : Pattern N (face k L)) :
    plateLayer k L β i p r l x = (Prism.spin N (face k L) hβ).b x * (Prism.spin N (face k L) hβ).b x := by
  change Real.exp (within β p r l * lateral left right x + ((if l = 0 then 0 else 0) +
    if l = 0 + 0 then 0 else 0) * height i x) = _
  rw [Prism.spin_b, ← sq, Prism.endWeight_sq, weight_lateral, within,
    ite_eq_left (⟨h1, h2⟩ : p ≤ l ∧ l ≤ r)]
  simp

private theorem layer_outside (β : ℝ) (i : Fin N) {p r l : ℕ} (h : ¬ (p ≤ l ∧ l ≤ r))
    (x : Pattern N (face k L)) : plateLayer k L β i p r l x = 1 := by
  change Real.exp (within β p r l * lateral left right x + ((if l = 0 then 0 else 0) +
    if l = 0 + 0 then 0 else 0) * height i x) = 1
  rw [within, ite_eq_right h]
  simp

private theorem link_inside {β : ℝ} {p r l : ℕ} (h1 : p ≤ l) (h2 : l < r)
    (x y : Pattern N (face k L)) :
    linkWeight β p r l (x, y) = Prism.kernel N (face k L) β x y := by
  change Real.exp (across β p r l * _) = _
  rw [across, ite_eq_left (⟨h1, h2⟩ : p ≤ l ∧ l < r), Prism.kernel_apply]

private theorem link_outside {β : ℝ} {p r l : ℕ} (h : ¬ (p ≤ l ∧ l < r))
    (z : Pattern N (face k L) × Pattern N (face k L)) : linkWeight β p r l z = 1 := by
  change Real.exp (across β p r l * _) = 1
  rw [across, ite_eq_right h, zero_mul, Real.exp_zero]

private abbrev rest (k : Fin 3) (L : ℕ) (β : ℝ) (i : Fin N) (p r : ℕ) :
    ℕ → ℕ → C(Plate k L → Spin N, ℝ) :=
  tail (prior (Plate k L) N) (plateLayer k L β i p r) (linkWeight β p r)

private theorem rest_succ (β : ℝ) (i : Fin N) (p r n l : ℕ) (x : Pattern N (face k L)) :
    rest k L β i p r (n + 1) l x = plateLayer k L β i p r l x *
      ∫ y, linkWeight β p r l (x, y) * rest k L β i p r n (l + 1) y ∂prior (Plate k L) N := rfl

private theorem rest_after (β : ℝ) (i : Fin N) {p r : ℕ} (n l : ℕ) (h : r < l)
    (x : Pattern N (face k L)) : rest k L β i p r n l x = 1 := by
  induction n generalizing l x with
  | zero => exact layer_outside β i (by omega) x
  | succ n ih =>
    rw [rest_succ, layer_outside β i (by omega), one_mul]
    simp only [link_outside (β := β) (show ¬ (p ≤ l ∧ l < r) by omega), one_mul,
      ih (l + 1) (by omega), integral_const, probReal_univ, one_smul]

private theorem rest_inside {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) {p r : ℕ} (q d l : ℕ) (hp : p ≤ l)
    (hr : l + d = r) (x : Pattern N (face k L)) :
    rest k L β i p r (d + q) l x =
      (Prism.spin N (face k L) hβ).b x * (Prism.spin N (face k L) hβ).state d x := by
  induction d generalizing l x with
  | zero =>
    rw [Prism.Transfer.state_zero, ← layer_inside hβ i (r := r) hp (by omega) x]
    rcases q with _ | q
    · rfl
    · rw [show 0 + (q + 1) = q + 1 by omega, rest_succ]
      simp only [link_outside (β := β) (show ¬ (p ≤ l ∧ l < r) by omega),
        rest_after β i q (l + 1) (show r < l + 1 by omega), integral_const, probReal_univ, one_smul,
        mul_one]
  | succ d ih =>
    rw [show d + 1 + q = d + q + 1 by omega, rest_succ, layer_inside hβ i hp (by omega),
      Prism.Transfer.state_succ_apply, mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [link_inside hp (by omega), ih (l + 1) (by omega) (by omega), Prism.spin_T, Prism.spin_b]
    ring

private theorem rest_before {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) {p r : ℕ} (q d c l : ℕ)
    (hc : l + c = p) (hr : p + d = r) :
    ∫ x, rest k L β i p r (c + (d + q)) l x ∂prior (Plate k L) N =
      (Prism.spin N (face k L) hβ).partition d := by
  induction c generalizing l with
  | zero =>
    rw [zero_add]
    exact integral_congr_ae (Eventually.of_forall fun x => rest_inside hβ i q d l (by omega) (by omega) x)
  | succ c ih =>
    rw [← ih (l + 1) (by omega), show c + 1 + (d + q) = c + (d + q) + 1 by omega]
    simp only [rest_succ, layer_outside β i (show ¬ (p ≤ l ∧ l ≤ r) by omega), one_mul,
      link_outside (β := β) (show ¬ (p ≤ l ∧ l < r) by omega), integral_const, probReal_univ, one_smul]

/-- The partition function of the active interval of layers. -/
theorem partition_interval {β : ℝ} (hβ : 0 ≤ β) (i : Fin N) (p d q : ℕ) :
    partition (exchange (N := N) (source (left (k := k) (L := L)) (p + (d + q)))
      (sink right (p + (d + q))) (active (p + (d + q)) β p (p + d))) =
        (Prism.spin N (face k L) hβ).partition d := by
  classical
  have h1 := partition_column (N := N) (u := left (k := k) (L := L)) (v := right)
    (p + (d + q)) β p (p + d) 0 0 i 0 0
  have h2 : energy (N := N) (left (k := k) (L := L)) right (p + (d + q)) β p (p + d) 0 0 i 0 0 =
      exchange (source left (p + (d + q))) (sink right (p + (d + q)))
        (active (p + (d + q)) β p (p + d)) := by
    funext σ
    simp [energy, LayerBridge.Capacity.field]
  rw [h2] at h1
  rw [h1]
  exact rest_before hβ i q d p 0 (zero_add p) rfl

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder
end
