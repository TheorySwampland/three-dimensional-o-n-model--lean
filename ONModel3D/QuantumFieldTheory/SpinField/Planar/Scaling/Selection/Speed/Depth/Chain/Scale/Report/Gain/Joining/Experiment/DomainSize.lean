module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Domain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Size

/-! An exponential bound on the central radius controls the full chart even after numbering every admissible exterior cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution number origin embed turn)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Translation.Placement (Beyond)
open scoped Classical Topology

namespace Domain

variable {n N : ℕ} {R : Resolution} {d : Spacing}
    {i j : Fin (R.count n)}

theorem subset (R : Resolution) (n N : ℕ) (d : Spacing) :
    zone R n N d ⊆ box (N+R.count n) := by
  refine Finset.union_subset (Critical.Cut.box_subset (Nat.le_add_right N _)) ?_
  intro z hz
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
  exact bounded N i

theorem size {s : ℕ → ℕ} {C b : ℝ} (R : Resolution) (d : ℕ → Spacing)
    (hb : 1 ≤ b) (hC : 0 ≤ C) (hs : ∀ᶠ n in atTop, (s n:ℝ) ≤ C*b^n) :
    ∃ B > (0:ℝ), ∀ᶠ n in atTop, ((zone R n (s n) (d n)).card:ℝ)+1 ≤ B^n := by
  refine Translation.size_of_box (r := fun n => s n + R.count n)
    (b := max b ((R.b:ℝ)^3)) (C := C+8*(2*(R.N:ℝ))^3)
    (hb.trans (le_max_left ..)) (by positivity) ?_
  filter_upwards [hs] with n hn
  refine ⟨subset _ _ _ _,?_⟩
  rw [Nat.cast_add,R.count_eq,add_mul]
  exact add_le_add (hn.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (zero_le_one.trans hb) (le_max_left ..) n) hC))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (le_max_right ..) n)
      (by positivity))

end Domain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
