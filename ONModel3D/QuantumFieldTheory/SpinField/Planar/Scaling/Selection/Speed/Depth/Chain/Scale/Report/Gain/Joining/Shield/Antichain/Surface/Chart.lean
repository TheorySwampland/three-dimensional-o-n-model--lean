module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Surface.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Under a common spherical placement, an ancestral cube controls all descendant centers. This does not require an upper bound on the chart coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch

open Set Metric
open scoped Classical
open Shield.Frontier.Letter.Physical.Ancestor (names)
open Shield.Lattice (size size_pos point point_eq centerAt locate)
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
variable {m ℓ N i h j : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {b c C D r : ℝ} {z : Space} {o : Shield.Lattice.Space}
set_option maxHeartbeats 900000

def placed (z : Space) (o : Shield.Lattice.Space) (b : ℝ) (x : Shield.Lattice.Space) :=
  chart z (b • (x-o))

theorem placed_dist (hb : 0 < b) (x y : Shield.Lattice.Space) :
    dist (placed z o b x) (placed z o b y) ≤ 2*b*dist x y := by
  let u := b • (x-o)
  let v := b • (y-o)
  have he : Real.sqrt (unit u * unit v) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one,((mul_le_of_le_one_left (unit_pos v).le (unit_le u)).trans (unit_le v)).trans_eq
      (one_pow 2).symm⟩
  rw [placed,placed,chart_dist]
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) he).trans ?_
  refine (Current.Multiple.radius_le_norm _).trans_eq ?_
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg hb.le,
    dist_eq_norm,mul_assoc]

def near (z : Space) (o : Shield.Lattice.Space) (b : ℝ) (m ℓ N : ℕ)
    (v : ℕ × Site) := placed z o b (centerAt m ℓ N v.1 v.2)

theorem ancestral_dist (hb : 0 < b) (x : L.Index) (j : ℕ) :
    dist (placed z o b (point L ℓ N x))
      (near z o b m ℓ N (j,index 0 (Experiment.Layout.radius m ℓ j) (L.position ℓ x))) ≤
        b * size m ℓ N j := by
  have h₀ := locate (m:=m) (ℓ:=ℓ) (N:=N) (L.position ℓ x) j
  rw [Shield.Lattice.loc,point_eq] at h₀
  refine (placed_dist hb _ _).trans ((mul_le_mul_of_nonneg_left h₀.le ?_).trans_eq ?_)
  · positivity
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Gap.Branch
end
