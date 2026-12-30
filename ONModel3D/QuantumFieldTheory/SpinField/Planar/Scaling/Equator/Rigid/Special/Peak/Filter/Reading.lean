module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Linear

/-! Supports and centering of scalar readings and their central differences.
Subtracting a gradient commutes with a change of scale. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter

open Critical NonGaussian MeasureTheory
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Displacement (central step shift_mean InBox inBox_bounded)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)

variable {ν : Grid.Law} {s r t : ℝ} {X Y : Observable}

theorem Reading.zero (ν : Grid.Law) (r : ℝ) : Reading ν r 0 :=
  ⟨.of_continuous continuous_const, fun _ _ _ => rfl, by simp⟩

theorem Reading.mono (h : Reading ν r X) (hrt : r ≤ t) : Reading ν t X :=
  ⟨h.bounded, dependsOn_box_mono (Nat.floor_mono hrt) h.support, h.mean_zero⟩

theorem Reading.smul (h : Reading ν r X) (c : ℝ) : Reading ν r (c • X) := by
  refine ⟨h.bounded.smul c, fun _ _ he => congrArg (c • ·) (h.support he), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, h.mean_zero, mul_zero]

theorem Reading.sub (h : Reading ν r X) (k : Reading ν r Y) : Reading ν r (X - Y) := by
  refine ⟨h.bounded.sub k.bounded, fun _ _ he => congrArg₂ (· - ·) (h.support he) (k.support he), ?_⟩
  simp only [Pi.sub_apply, integral_sub (h.bounded.integrable ν) (k.bounded.integrable ν),
    h.mean_zero, k.mean_zero, sub_zero]

theorem Reading.add (h : Reading ν r X) (k : Reading ν r Y) : Reading ν r (X + Y) := by
  simpa only [neg_one_smul, sub_neg_eq_add] using h.sub (k.smul (-1))

theorem Reading.inBox (h : Reading ν r X) : InBox ν ⌊r⌋₊ X :=
  inBox_bounded ν h.bounded h.support

theorem Reading.central (h : Reading ν r X) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 ≤ r) (i : Fin 3) : Reading ν (r+1) (Displacement.central i X) := by
  have hl : ⌊r⌋₊+1 ≤ ⌊r+1⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (Nat.floor_le hr) 1
  refine ⟨((h.bounded.translate _).sub (h.bounded.translate _)).smul _,
    dependsOn_box_mono hl (h.inBox.central hν i).dependsOn, ?_⟩
  have hi (u : Site) : Integrable (shift u X) ν.toMeasure := (h.bounded.translate u).integrable ν
  simp only [Displacement.central, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    integral_const_mul, integral_sub (hi _) (hi _), shift_mean hν h.bounded.1, sub_self, mul_zero]

theorem Reading.grad (h : Reading ν r X) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 0 ≤ r) (s : ℝ) (i : Fin 3) : Reading ν (r+1) (WallFilter.grad s X i) :=
  (h.central hν hr i).smul s

theorem grad_smul (s c : ℝ) (X : Observable) : grad s (c • X) = c • grad s X := by
  funext i
  rw [Pi.smul_apply, grad_apply, grad_apply, shift_smul, shift_smul, ← smul_sub, smul_comm]

theorem grad_zero (s : ℝ) : grad s 0 = 0 := by
  simpa only [zero_smul] using grad_smul s 0 0

theorem grad_add (s : ℝ) (X Y : Observable) : grad s (X+Y) = grad s X + grad s Y := by
  rw [← sub_neg_eq_add, ← neg_one_smul ℝ Y, grad_sub, grad_smul, neg_one_smul, sub_neg_eq_add]

theorem grad_rescale (s : ℝ) (X : Observable) {R : ℝ} (hR : 0 < R) :
    grad s X = (s / R) • grad R X := by
  funext i
  rw [Pi.smul_apply, grad, grad, smul_smul, div_mul_cancel₀ _ hR.ne']

theorem curl_add_grad (s t : ℝ) (V : Fin 3 → Observable) (X : Observable) (i j : Fin 3) :
    curl s (V + grad t X) i j = curl s V i j := by
  have he := curl_sub_grad s t V ((-1:ℝ) • X) i j
  rwa [grad_smul, neg_one_smul, sub_neg_eq_add] at he

theorem Curled.add_grad {e : ℝ} {V : Fin 3 → Observable} (h : Curled s V e)
    (t : ℝ) (X : Observable) : Curled s (V + grad t X) e := by
  intro f hf i j
  rw [curl_add_grad]
  exact h f hf i j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter
end
