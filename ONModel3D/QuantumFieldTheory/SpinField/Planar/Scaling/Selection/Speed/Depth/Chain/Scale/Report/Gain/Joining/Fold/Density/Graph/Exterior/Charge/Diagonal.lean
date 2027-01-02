module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Row

/-! Read the transposed convolution in a diagonal jet. This identity uses the same physical inverse at every degree of the jet and contributes the vacuum only once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Time (Margin extent)
open Flow.Room (Ample)
open QFTInfra.Foundation (Point)
open Real (exp log)
open scoped Topology Classical

set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {δ θ : ℝ} {α u : Wide}

variable (a : Ample F N F.bound) (hf : Flow.Fit F)
    (h : Margin F δ) (s : F.Solvable ι N r o V)
local notation "D₁" => Time.density s h.unit h.arm
local notation "τ₀" => Time.discount F δ

open Resolve Meet Selection.Path Selection.Path.Series Move
open Meet.Resolvent (Sequence)
open scoped _root_.Ring

variable {s} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ η : ℝ} {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X (Table.Map F.Tone)} {R₀ : Family ℕ X (X →L[ℝ] Fin r → ℝ)}
    {Y : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled))}
    {B : Family ℕ X ((X →L[ℝ] Fin r → ℝ) →L[ℝ] Both (X →L[ℝ] Table.Map Hulled))}
    {A Z : Family ℕ X (Table.Map (ℤ × κ × κ))}
    {W : Table.Map F.Tone → Table.Map (ℤ × κ × κ)}
local notation "base₀" => F.slice o α.width
local notation "place₀" => F.put o α.width

open Finset
variable {s₁ i : ℕ} {x y : X} {t : ℤ}
local notation "Z₀" => fun m => row (κ × κ) t (A s₁ m (fun _ => x))
local notation "I₀" => fun j => bundle a hf h α (branch t (Y s₁ j (fun _ => x)) y)

omit [Nonempty κ] in
theorem diagonal (hi : η ∈ Set.Ioo (0:ℝ) γ) :
    branch t (column a hf h α η γ A Y s₁ i (fun _ => x)) y =
      (∑ m ∈ range (i+1), active F ((Z₀) m) ((I₀) (i-m))) +
        weight (η/γ) t • inactive F ((I₀) i) := by
  let U := couple X (upperMap a hf h α)
  let L := direct X η γ (lowerMap a hf h α)
  change branch t (Series.product U A Y s₁ i (fun _ => x) +
    L (Y s₁ i (fun _ => x))) y = _
  rw [Series.diag,map_add,map_sum,_root_.add_apply,_root_.sum_apply]
  refine congrArg₂ (· + ·) (sum_congr rfl fun m _ => ?_) ?_
  · unfold U
    rw [couple_read]
    rfl
  unfold L
  rw [direct_read hi]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
