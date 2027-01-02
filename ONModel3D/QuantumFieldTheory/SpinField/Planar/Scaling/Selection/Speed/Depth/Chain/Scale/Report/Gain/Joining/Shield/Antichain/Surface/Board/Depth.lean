module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Board.Scale

/-! Identify a stored slot at depth k with the original physical spacing in the terminal chart. This equality is independent of the particular starting grid. -/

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

def concrete (m N ℓ : ℕ) (s : Spacing) (hr : 0 < r) (z : Space) : Window m where
  pole := z
  origin := 0
  dilation := s.val*r
  positive := mul_pos s.property hr
  grid := ℓ
  last := N

theorem level_size (hk : k ≤ N) :
    size m ℓ (N+1) (N-k+1) = (W⁻¹)^k := by
  have hp := pow_pos (width_real m) k
  apply mul_right_cancel₀ hp.ne'
  rw [inv_pow,inv_mul_cancel₀ hp.ne',← size_later,
    show N-k+1+k = N+1 by omega,size_self]

theorem center_at (hk : k ≤ N) (x : Site) :
    (concrete m N ℓ s hr z).atCell (N-k) x =
      chart z (s.val • ((W⁻¹)^k • r • embed x)) := by
  rw [atCell,placed]
  dsimp only [concrete]
  rw [sub_zero,level_size ℓ hk]
  change chart z ((s.val*r) • ((W⁻¹)^k • embed x)) = _
  rw [← smul_smul s.val r,smul_comm r]

theorem cutoff (hk : k ≤ N) :
    (concrete m N ℓ s hr z).pitch (N-k) = s.val * (r*(W⁻¹)^k) / 16 := by
  rw [pitch]
  dsimp only [concrete]
  rw [level_size ℓ hk,mul_assoc]

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
