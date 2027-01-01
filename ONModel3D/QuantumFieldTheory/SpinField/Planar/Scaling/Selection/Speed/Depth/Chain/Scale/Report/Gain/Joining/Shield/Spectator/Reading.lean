module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Token
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Accuracy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Convergence of every separated coefficient of the short program, with its actual support labels and individual axial units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Geometry
open QFTInfra.Foundation (Point Config radius)
open Critical NonGaussian MeasureTheory Filter Stress.Fixed Network
open Network.Diagram (Shape Data Leg Branch Chain size first)
open Equator.Rigid (axialUnit normalizedKernel Growth)
open Cut (Atom label)
open scoped Topology Classical
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {s : Shape} {x : Data s} {B : ℕ} {A Δ ε : ℝ} {R τ : Spacing} {t : ℕ → ℝ}
open Network.Flow Network.Flow.Mark
variable {w : Multiset (Atom s)} {hν : IsFreeBoundaryState betaChi ν}
  {L : Mark.Space ℝ →ₗ[ℝ] ℝ} {T : ℝ}

theorem raw_tendsto (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ha : Vanishing (fun j => spacing (t j)))
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (spacing (t j))) atTop (𝓝 Q))
    (hs : Critical.Interaction.Scales Q Δ)
    (hL : Mark.Agrees L (normalizedKernel Q) Δ)
    (hQ : Mobius.Table.Symmetric (normalizedKernel Q))
    (hf : ∀ᶠ j in atTop, Tree.Fits R (t j) A B x)
    (hB : (0:ℝ) < B) (τ : Spacing) (he : 0 ≤ ε) (hw : Safe B ε x w) :
    Tendsto (fun j => Short.raw hν τ R (t j) B x w) atTop
      (𝓝 (L (w.map (Mark.token ℝ ∘ label τ B hB x)).prod)) := by
  let f := label τ B hB x
  have hd := Source.distinct τ hB he hw
  rw [print_tokens hL hQ hd]
  have hw' (i : Fin w.toList.length) : Allowed (w.toList.get i) :=
    hw.allowed _ (Multiset.mem_toList.mp (List.get_mem _ _))
  have hm := tendsto_finsetProd Finset.univ fun i _ =>
    moving_ratio hν hS hp ha hl hs (f (w.toList.get i)).2.1.property (mesh_limit ha hf hB τ (hw' i))
  let y := fun i => (f (w.toList.get i)).1
  have hi : Function.Injective y := hd.interior.2
  let v := fun j i => site R (t j) B x (w.toList.get i)
  have hy : Tendsto (fun j => Stress.position (spacing (t j)) ∘ v j) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    change Tendsto _ _ (𝓝 (label τ B hB x (w.toList.get i)).1)
    rw [Cut.label_loc]
    exact (approach ha hf (hw' i)).1
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hu := hg.unit hν hS hp (show Q ∈ clusterLaws ν S p from ⟨_,ha,hl⟩)
  have hi' := Equator.Rigid.axialUnit_kernel hν hS hp ha hl hu
    (fun i => (f (w.toList.get i)).2.2) hi hy
  refine (hm.mul hi').congr fun j => ?_
  simp only [f,Cut.label_color,v]
  exact (raw_moment hν R τ (t j) B x w).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
