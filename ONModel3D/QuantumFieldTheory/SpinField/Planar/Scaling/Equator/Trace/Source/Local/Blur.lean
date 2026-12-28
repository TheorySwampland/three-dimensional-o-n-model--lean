module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Cut

/-! Lattice box means of the velocity potentials. Averaging first
keeps every centered derivative exact on an interior plateau. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian
open Difference (delta step)

def blur (r : ℕ) (f : Site → ℝ) (y : Site) : ℝ :=
  ((box r).card : ℝ)⁻¹ * ∑ z ∈ box r, f (y + z)

variable (r : ℕ) (f g : Site → ℝ)

theorem blur_add :
    blur r (fun y => f y + g y) = fun y => blur r f y + blur r g y := by
  funext y
  rw [blur, Finset.sum_add_distrib, mul_add]
  rfl

theorem blur_sub :
    blur r (fun y => f y - g y) = fun y => blur r f y - blur r g y := by
  funext y
  rw [blur, Finset.sum_sub_distrib, mul_sub]
  rfl

theorem blur_mul (c : ℝ) :
    blur r (fun y => c * f y) = fun y => c * blur r f y := by
  funext y
  rw [blur, ← Finset.mul_sum, mul_left_comm]
  rfl

theorem blur_sum {ι : Type*} (s : Finset ι) (F : ι → Site → ℝ) :
    blur r (fun y => ∑ i ∈ s, F i y) = fun y => ∑ i ∈ s, blur r (F i) y := by
  funext y
  simp only [blur, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem blur_delta (i : Fin 3) : delta i (blur r f) = blur r (delta i f) := by
  funext y
  simp only [delta, blur, Finset.sum_sub_distrib, mul_sub, add_right_comm y (step i),
    show ∀ z : Site, y - step i + z = y + z - step i from fun z => by abel]

theorem card_pos (r : ℕ) : 0 < ((box r).card : ℝ) :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, by simp [mem_box_norm]⟩)

variable {r f}

theorem blur_eq {y : Site} {c : ℝ} (h : ∀ z ∈ box r, f (y + z) = c) :
    blur r f y = c := by
  rw [blur, Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ (card_pos r).ne']

theorem blur_const (r : ℕ) (c : ℝ) : blur r (fun _ => c) = fun _ => c :=
  funext fun _ => blur_eq (fun _ _ => rfl)

theorem blur_support (r : ℕ) {M : ℕ} (h : ∀ y ∉ box M, f y = 0) :
    ∀ y ∉ box (M + r), blur r f y = 0 := by
  intro y hy
  refine blur_eq fun z hz => h _ fun hu => hy ?_
  rw [mem_box_norm, Nat.cast_add]
  simpa only [add_sub_cancel_right] using
    (norm_sub_le (y + z) z).trans (add_le_add (mem_box_norm.mp hu) (mem_box_norm.mp hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
