module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Pass

/-! Preserve the one-site replacement identities under finite
signed summation and pointwise limits. Thus no uniform norm limit
of an exterior test has to be assumed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Finset Network Network.Flow
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Grid gap_lower)
open Letter.Period.Magnetic.Report (center site site_inj Grading mesh_pos center_gap)
open Network.Flow.Slot (scale scale_lattice scale_le_one Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match.Stair (norm_point)
open Recovery.Letter (Word)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v : ℝ} {n m : ℕ}
    (ℓ : ℕ)
local notation "r" => Subtype.val (scale F ℓ)
open Letter.Period.Magnetic.Initial (Separate Tested product_tested)
open Letter.Period.Magnetic.Initial.Place (Invariant mixed)
open Letter.Period.Magnetic.Recovery (Exterior)
open Letter.Period.Magnetic.Recovery.Full (socket socket_exterior)
open Acceleration.Support (Space toSlot)
open Function (update update_self update_of_ne)

variable (θ : Wide) {V : Finset Site}
    (hA : 1 ≤ F.protect) (hu : (scale F ℓ).val/2 < 1/2)
    (o : F.Tables)
local notation "E" => Space F (r/2) r {0}

open Filter
open scoped Topology

theorem pass_sum {ι : Type} (s : Finset ι) (a : ι → ℝ)
    (P : ι → ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ)
    (h : ∀ i ∈ s, Pass ℓ θ hA hu o (P i)) :
    Pass ℓ θ hA hu o (∑ i ∈ s, a i • P i) := by
  intro b c he y x
  change (∑ i ∈ s, a i • P i) (Function.update y x b) =
    (∑ i ∈ s, a i • P i) (Function.update y x c)
  simp only [_root_.sum_apply,_root_.smul_apply]
  exact sum_congr rfl fun i hi => congrArg (a i • ·) (h i hi _ _ he y x)

theorem pass_limit {ι : Type} {l : Filter ι} [l.NeBot]
    {P : ι → ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ}
    {O : ContinuousMultilinearMap ℝ (fun _ : ↥V => E) ℝ}
    (h : ∀ᶠ i in l, Pass ℓ θ hA hu o (P i))
    (ht : ∀ y, Tendsto (fun i => P i y) l (𝓝 (O y))) :
    Pass ℓ θ hA hu o O := by
  intro b c he y x
  have hh : (fun i => P i (Function.update y x b)) =ᶠ[l]
      fun i => P i (Function.update y x c) := h.mono fun _ hi => hi _ _ he y x
  exact tendsto_nhds_unique (ht _) ((ht _).congr' hh.symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
