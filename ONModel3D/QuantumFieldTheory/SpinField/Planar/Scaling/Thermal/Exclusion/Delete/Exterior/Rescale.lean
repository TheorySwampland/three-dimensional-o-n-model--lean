module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Neighbor

/-! A single normalization acts simultaneously on the two vacuum legs.
The ground-mode relation survives rescaling of both lattice kernels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Positive (Board radius size read rescale read_scaled)
open Detection.Mixing (Resolution Pairing distance reflection)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
    {a s : ℝ} {x : Resolution P} {D : P.E →L[ℝ] P.E}

private theorem reflect {r t : ℕ} {K : Detection.Positive.Kernel ↥(Detection.Positive.square r)}
    {J : Detection.Positive.Kernel ↥(Detection.Positive.square t)} (hs : 0 ≤ s) (p : ℕ) :
    reflection (read _ (K.scaled hs)) (read _ (J.scaled hs)) p =
      s^2 * reflection (read _ K) (read _ J) p := by
  rw [reflection,reflection,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [read_scaled]
  ring

private theorem diagonal {a b : ℝ} {K : Board.Patch N a} {J : Board.Patch N b}
    {r : ι → ℕ} {u v : P.E} (hs : 0 ≤ s)
    (h : Tendsto (fun i => reflection (read _ (K i)) (read _ (J i)) (r i)) l
      (𝓝 ⟪u,v⟫_ℝ)) :
    Tendsto (fun i => reflection (read _ ((K i).scaled hs)) (read _ ((J i).scaled hs)) (r i)) l
      (𝓝 ⟪s • u,s • v⟫_ℝ) := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq]
  exact (h.const_mul (s^2)).congr fun _ => (reflect hs _).symm

theorem scaled_neighbor {K : Board.Patch N (a / 2)} {J : Board.Patch N a}
    (hd : 0 ≤ P.bottom χ) (hx : P.project χ (x.state 0) = x.state 0)
    (hs : 0 ≤ s) (hD : ‖D‖ ≤ 1)
    (h : ∀ k, Pairing P l (fun i => read _ (K i)) (fun i => read _ (J i))
      (fun i => distance (radius a (N i)) k)
      (D (x.state (k+4))) (D (x.state (k+3)))) :
    Matches P χ l N (fun i => read _ ((K i).scaled hs)) (fun i => read _ ((J i).scaled hs))
      a ‖(rescale s x).state 0‖ := by
  refine neighbor (x := rescale s x) hd ?_ le_rfl hD ?_
  · change P.project χ (s • x.state 0) = _
    rw [map_smul,hx]
    rfl
  intro k
  change Pairing _ _ _ _ _ (D (s • x.state (k+4))) (D (s • x.state (k+3)))
  rw [map_smul,map_smul]
  exact ⟨diagonal hs (h k).source,diagonal hs (h k).joint,diagonal hs (h k).piece⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
