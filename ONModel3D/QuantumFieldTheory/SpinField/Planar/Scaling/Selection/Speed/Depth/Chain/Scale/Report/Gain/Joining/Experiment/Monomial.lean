module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rounding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Select

/-! Evaluate the product of magnetic marks as a functional on the same polynomial space used in the spherical panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open QFTInfra.Foundation (Point)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box point point_linear digit bits)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Menu (node rounded picked)
open Selection.Network.Flow.Slot (scale)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {m j : ℕ} {r s : ℝ} {x : Point 2}

open Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Acceleration.Menu (Signal fold)
open Selection.Letter.Packet.Field.Annulus.Symmetry (factor)
open Carrier.Spin (carryWord)

variable {A : Type} [Fintype A] {u Δ σ : ℝ} {n b k : ℕ}
    (q : Signal A F u Δ σ) {β : Group3 →* Equiv.Perm A}

def read (r : ℝ) (m j n b k : ℕ) (w : Word A m) : Mark.Space ℝ →ₗ[ℝ] ℝ :=
  functional fun zs : Multiset Mark.Leg =>
    (zs.map fun z => q.scalar j n b k z.2.2 (w (picked r (scale F j).val m z.1))).prod

theorem pattern (p : Flow.Pattern) (w : Word A m) :
    read q r m j n b k w (Mark.word ℝ (p.at F.ends.unit Frame.unit)) =
      q.weight r m j n b k p w := by
  have h : Mark.word ℝ (p.at F.ends.unit Frame.unit) =
      ∏ i, Mark.token ℝ (p.point i,F.ends.unit*Frame.unit.2,p.color i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    change Mark.token ℝ ((0 : Point 2)+(1:ℝ) • p.point i,F.ends.unit*Frame.unit.2,p.color i) = _
    rw [one_smul,zero_add]
  rw [h,read,functional_finset]
  simp only [Multiset.map_map,Function.comp_def]
  rfl

variable [Fintype κ]

theorem fold_at (w : Word A m) (a : κ → ℝ) :
    read q r m j n b k w (Mark.fill (Mark.column F ℝ) a) =
      fold F (fun i => q.weight r m j n b k (F.ends.inner i) w) a := by
  simp only [Mark.fill_apply,Mark.column,Frame.lowWord,map_sum,map_smul,pattern,
    Algebra.algebraMap_self, RingHom.id_apply,Acceleration.Menu.fold_apply]

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
