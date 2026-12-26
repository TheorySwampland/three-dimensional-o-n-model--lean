module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate.Extra.Selection

/-! Sum both types of extra crossing at arbitrary real vertical weights.
Each marked arrow attaches one leg to the second sheet, while the cuts
on the first sheet remove the two ordinary partners. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate

open NonGaussian.Bridge Sector
open Collision.Group (SummableAt mix)
open Collision.Group.Pair (extra)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) (w : I → ℝ)

theorem summable_extra (p n s t : I → ℕ) : SummableAt w (extra g p n s t) := by
  unfold extra
  simp only [add_mul]
  exact (sum_opposite g w p n s t).1.add (sum_repeated g w p n s t).1

theorem mix_extra :
    (fun p n s t => mix w (extra g p n s t)) =
      pairs w (fun i j => cutP g 0 i (cutN g 0 j (fun p n s t =>
        counted g w p n (s + Pi.single j 1) (t + Pi.single i 1)))) +
      pairs w (fun i j => cutN g 0 i (cutN g 0 j (fun p n s t =>
        counted g w p n (s + Pi.single i 1 + Pi.single j 1) t))) := by
  funext p n s t
  obtain ⟨h₁,he₁⟩ := sum_opposite g w p n s t
  obtain ⟨h₂,he₂⟩ := sum_repeated g w p n s t
  unfold extra
  simp only [add_mul,Pi.add_apply]
  rw [Group.mix_add h₁ h₂,he₁,he₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Truncate
