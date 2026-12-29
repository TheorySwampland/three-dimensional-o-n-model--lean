module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror.Gradient.Path

/-! The first-order term is grouped before the thermal mirror norm
is taken. The remaining local displacement errors have second order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Displacement (InBox step linearPart remainder remainder_diff remainder_zero
  rate rate_pos cost total_support first_support decompose)
open Mesh.Root (shiftSum total first)
open QFTInfra.LatticeMaximalCorrelation (shift incr shift_shift shift_sub shift_zero)
open Shell (mirror mirror_nonneg)

variable (b : Length.Band) {X : Observable} {r s : ℕ}

theorem remainder_inBox (hX : InBox (XY.freeState b) r X) (hr : 0 < r)
    {u : Site} (hu : u ∈ box r) : InBox (XY.freeState b) (r+r) (remainder u X) := by
  have hl : InBox (XY.freeState b) (r+1) (linearPart u X) :=
    InBox.sum fun i _ => (difference_inBox b hX i).smul _
  exact ((move_inBox b hX hu).sub (hX.enlarge (by omega))).sub (hl.enlarge (by omega))

private theorem remainder_le (hX : InBox (XY.freeState b) r X) (hr : 0 < r)
    (hs : r+r+1 ≤ s) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ u ∈ box r, ∀ i j,
      mirror (XY.freeState b) (shift u (incr (step j) (incr (step i) X))) s ≤ B)
    {u : Site} (hu : u ∈ box r) :
    mirror (XY.freeState b) (remainder u X) s ≤ 9 * (r:ℝ)^2 * B := by
  have hstep (v : Site) (hv : v ∈ box r) (i : Fin 3) :
      mirror (XY.freeState b) (remainder (v + step i) X - remainder v X) s ≤ 3*r*B := by
    rw [remainder_diff]
    let Y := incr (step i) X
    have hy := difference_inBox b hX i
    have hF (w : Site) (hw : w ∈ box r) : InBox (XY.freeState b) s (shift w Y) :=
      (move_inBox b hy hw).enlarge (by omega)
    have he (w : Site) (hw : w ∈ box r) (j : Fin 3) (_ : w+step j ∈ box r) :
        mirror (XY.freeState b) (shift (w+step j) Y - shift w Y) s ≤ B := by
      rw [← shift_shift,← shift_sub]
      exact h w hw i j
    simpa only [shift_zero] using path_le b hF hB he hv
  have hF (w : Site) (hw : w ∈ box r) : InBox (XY.freeState b) s (remainder w X) :=
    (remainder_inBox b hX hr hw).enlarge (by omega)
  have hu' := path_le b hF (B := 3*r*B) (by positivity) (fun w hw i _ => hstep w hw i) hu
  rw [remainder_zero,sub_zero] at hu'
  exact hu'.trans_eq (by ring)

theorem second (hX : InBox (XY.freeState b) r X) (hr : 0 < r) (hs : 8*r ≤ s)
    {u : Site} (hu : u ∈ box r) (i j : Fin 3) :
    mirror (XY.freeState b) (shift u (incr (step j) (incr (step i) X))) s ≤
      (rate / s)^2 * mirror (XY.freeState b) X (s/2) := by
  have hp : 0 < s := by omega
  let m := s/2 + s/4
  have h₁ := gradient_with_margin b hX (by omega : r ≤ s/2)
    (by dsimp [m]; omega : s/2 < m) (by dsimp [m]; omega) hp i
  have h₂ := gradient_with_margin b (difference_inBox b hX i) (by dsimp [m]; omega : r+1 ≤ m)
    (by dsimp [m]; omega : m < s-r) (by dsimp [m]; omega) hp j
  have h₃ := shift_le b (difference_inBox b (difference_inBox b hX i) j)
    (by omega : r+1+1 ≤ s-r) (by omega : s-r+r ≤ s) hu
  rw [sq,mul_assoc]
  exact h₃.trans (h₂.trans (mul_le_mul_of_nonneg_left h₁
    (div_nonneg rate_pos.le (Nat.cast_nonneg _))))

theorem error_le (hX : InBox (XY.freeState b) r X) (hr : 0 < r) (hs : 8*r ≤ s)
    {u : Site} (hu : u ∈ box r) :
    mirror (XY.freeState b) (remainder u X) s ≤
      cost * ((r:ℝ) / s)^2 * mirror (XY.freeState b) X (s/2) := by
  have hp : 0 ≤ (rate / s)^2 * mirror (XY.freeState b) X (s/2) :=
    mul_nonneg (sq_nonneg _) (mirror_nonneg ..)
  refine (remainder_le b hX hr (by omega : r+r+1 ≤ s) hp
    (fun _ hv => second b hX hr hs hv) hu).trans_eq ?_
  unfold cost
  ring

theorem decompose_le {W : Site → Observable}
    (hW : ∀ u ∈ box r, InBox (XY.freeState b) r (W u)) (hr : 0 < r) (hs : r+r ≤ s) :
    mirror (XY.freeState b) (shiftSum r W) s ≤ mirror (XY.freeState b) (total r W) s +
      (∑ i : Fin 3, mirror (XY.freeState b) (incr (step i) (first r W i)) s) +
      ∑ u ∈ box r, mirror (XY.freeState b) (remainder u (W u)) s := by
  have h₀ : InBox (XY.freeState b) s (total r W) := (total_support hW).enlarge (by omega)
  have h₁ (i) (_ : i ∈ Finset.univ) : InBox (XY.freeState b) s (incr (step i) (first r W i)) :=
    (difference_inBox b (first_support hW i) i).enlarge (by omega)
  have h₂ (u) (hu : u ∈ box r) : InBox (XY.freeState b) s (remainder u (W u)) :=
    (remainder_inBox b (hW u hu) hr hu).enlarge hs
  rw [decompose]
  refine (add_le b (h₀.add (InBox.sum h₁)) (InBox.sum h₂)).trans ?_
  exact add_le_add ((add_le b h₀ (InBox.sum h₁)).trans
    (add_le_add le_rfl (sum_le b h₁))) (sum_le b h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Mirror
