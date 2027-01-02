module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Depth

/-! The chart for each original observation is the same terminal chart as for the paid slots. Its scale is determined by the physical node itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Finset
open Shield.Lattice (size size_pos size_later size_self axis axis_dist axis_mul point)
open Stress.Fixed.Construction.Mesh.Root.Block (width index center)
open Acceleration.Register (Geometry width_real)
open scoped Classical
set_option maxHeartbeats 900000

namespace Window

variable {m j : ℕ} {r H u δ d : ℝ} {L : Experiment.Layout m} {A : Finset L.Index}
    {X Y V : Finset Site} {x y : Site}
    (w : Window m)
local notation "W" => (width m:ℝ)

open Critical (Spacing)
open Stress.Fixed.Construction.Mesh.Root (embed)
variable {N k : ℕ} (ℓ : ℕ) (s : Spacing) (hr : 0 < r) (z : Space)

include hr in
theorem observed (i : ↥L.nodes) (hi : i.val.1 ≤ N) :
    placed z 0 (s.val*r) (Shield.Lattice.point L ℓ (N+1) (Sum.inr i)) =
      chart z (s.val • ((W⁻¹)^(N-i.val.1) • r • embed i.val.2)) := by
  have he := center_at (m:=m) ℓ s hr z (Nat.sub_le N i.val.1) i.val.2
  rw [Nat.sub_sub_self hi] at he
  exact he

theorem local_radius (i : ↥L.nodes) (hi : i.val.1 ≤ N) :
    (s.val*r) * size m ℓ (N+1) (L.level (Sum.inr i)) / 16 =
      s.val * (r * (W⁻¹)^(N-i.val.1)) / 16 := by
  have hh := level_size (m:=m) ℓ (Nat.sub_le N i.val.1)
  rw [Nat.sub_sub_self hi] at hh
  change (s.val*r) * size m ℓ (N+1) (i.val.1+1) / 16 = _
  rw [hh,mul_assoc]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
