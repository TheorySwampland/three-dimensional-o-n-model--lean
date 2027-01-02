module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Align.Word

/-! The insertion center may use any grid point within one
coordinate step of the floor. Adding one to the common translation
centers the two possible rounding carries at zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset

open Critical Network
open Network.Flow (Frame)
open Network.Flow.Mark (Leg Book)
open QFTInfra.Foundation (Point)
open Limb (known lattice)
open scoped Classical

variable {κ : Type} [Fintype κ]

def tied (F : Frame κ) (b : Book κ) (z z₀ : Point 2) (d r : Spacing) (n : ℕ)
    (e : Site) (a : Leg) :=
  if known F b z d r n a then Reconcile.Shift.move e (Limb.tied F b z z₀ d r n a) else lattice d z₀ a

theorem carry (x y z : ℝ) (d : Spacing) :
    ⌊(y-x)/d.val⌋ = ⌊(z-x)/d.val⌋ + ⌊(y-z)/d.val⌋ ∨
    ⌊(y-x)/d.val⌋ = ⌊(z-x)/d.val⌋ + ⌊(y-z)/d.val⌋ + 1 := by
  have h := Int.floor_add_eq_or ((z-x)/d.val) ((y-z)/d.val)
  rw [← add_div,add_comm (z-x),sub_add_sub_cancel] at h
  exact h

theorem letter (F : Frame κ) (b : Book κ) (z z₀ x : Point 2) (d r : Spacing) (n : ℕ)
    (a : Leg) {e : Site} (he : ‖e‖ ≤ 1) :
    Nearby (lattice d x a) (Reconcile.Shift.move (Collision.cell d (z₀-x) + 1) (tied F b z z₀ d r n e a)) := by
  refine ⟨?_,(pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 2)).mpr fun k => ?_⟩
  · rw [tied]
    split
    · next hh => rw [Limb.tied,ite_eq_left hh]; rfl
    · rfl
  have h₁ := carry (x k) (a.1 k) (z₀ k) d
  have h₂ := carry (z₀ k) (a.1 k) (z k) d
  have hk := (pi_norm_le_iff_of_nonneg zero_le_one).mp he k
  rw [Int.norm_eq_abs] at hk
  have hk' : |e k| ≤ (1:ℤ) := by exact_mod_cast hk
  rw [abs_le] at hk'
  rw [tied]
  split
  · next hh =>
    rw [Limb.tied,ite_eq_left hh]
    change ‖⌊(a.1 k-x k)/d.val⌋ - ((⌊(z₀ k-x k)/d.val⌋ + 1) +
      (e k + (⌊(z k-z₀ k)/d.val⌋ + ⌊(a.1 k-z k)/d.val⌋)))‖ ≤ 2
    rw [Int.norm_eq_abs]
    exact_mod_cast (show |⌊(a.1 k-x k)/d.val⌋ - ((⌊(z₀ k-x k)/d.val⌋ + 1) +
      (e k + (⌊(z k-z₀ k)/d.val⌋ + ⌊(a.1 k-z k)/d.val⌋)))| ≤ (2:ℤ) by rw [abs_le]; omega)
  change ‖⌊(a.1 k-x k)/d.val⌋ - ((⌊(z₀ k-x k)/d.val⌋ + 1) + ⌊(a.1 k-z₀ k)/d.val⌋)‖ ≤ 2
  rw [Int.norm_eq_abs]
  exact_mod_cast (show |⌊(a.1 k-x k)/d.val⌋ - ((⌊(z₀ k-x k)/d.val⌋ + 1) +
    ⌊(a.1 k-z₀ k)/d.val⌋)| ≤ (2:ℤ) by rw [abs_le]; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Align.Offset
end
