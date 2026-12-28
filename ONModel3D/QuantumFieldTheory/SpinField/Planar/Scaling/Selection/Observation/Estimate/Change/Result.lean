module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Plan
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! # The lattice Ward prices from the nine-rectangle estimate -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Grid (Law)
open Displacement
open Displacement renaming central → derivative
open Shell (mirror)
open Equator.Peak.Wall (terminal tendsto_terminal)
open Speed (spacing error)
open scoped Topology
open Stress.Fixed.Construction.Mesh.Grid

variable {ν : Law} {A C γ c H p α κ ξ : ℝ} {k : ℕ}
    {W : Grid.Window} {Y : Marks}

theorem uniform_of_nine (hν : IsFreeBoundaryState betaChi ν) (hn : NineStep hν)
    (W : Grid.Window) (Y : Marks) (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hC : 102 ≤ C)
    (hγ : 1 < A*γ) (hc : 0 < c) (hH : 0 < H) (p : ℝ) :
    Uniform ν (Net.reading W ν Y k) A C γ c H p := by
  have ht := Current.bounded_twist
  obtain ⟨_,_,ha,_,hB,ho⟩ := oddGain_of_singleBox hν ht (hn.single_of_twist ht)
  obtain ⟨_,_,hb,hD,he⟩ := evenGain hν ht
  exact uniform hν ht (Shell.detects hν ht) ho he ha hb hB hD W Y hk hA hC hγ hc hH p

/-- The occupied-score comparison needs the ordinary root theorem
only on the chosen schedule. -/
theorem change (hν : IsFreeBoundaryState betaChi ν) (hn : NineStep hν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hC : 102 ≤ C)
    (hγ : 1 < A*γ) (hc : 0 < c) (hH : 0 < H) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hη : ξ < 1/200 * (α/20) * κ)
    (hr : RootBound ν (Net.reading W ν Y k) (reportScale α κ) A C γ c H p) (t₀ : ℝ) :
    Ward.ChangeBound (fun t => reading (Net.reading W ν Y k)
      (reportScale α κ) A (terminal t)) t₀ α κ ξ := by
  have h := uniform_of_nine hν hn W Y hk hA hC hγ hc hH p
  exact (h.interval hν hk hA hp hξ hξ' hη hr).change hξ hξ' t₀

/-- The variable-width root theorem supplies both uniform prices.
The Ward observations may use any sufficiently late starting time. -/
theorem prices (hν : IsFreeBoundaryState betaChi ν) (hn : NineStep hν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hC : 102 ≤ C)
    (hγ : 1 < A*γ) (hc : 0 < c) (hH : 0 < H) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hη : ξ < 1/200 * (α/20) * κ)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p) :
    let V := fun t => reading (Net.reading W ν Y k) (reportScale α κ) A (terminal t)
    (∀ C : ℝ, 0 < C → ∃ B : ℝ, ∀ᶠ t in atTop, ∀ s : ℝ,
      |s-t| ≤ C * t^ξ → Ward.price₃ (V t) s ≤ B) ∧
    ∃ K : ℝ, ∀ᶠ t₀ : ℝ in atTop,
      (∀ t ≥ t₀, signal V t ≤ K) ∧
      (∀ t ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V t σ i j)) ∧
      Ward.ChangeBound V t₀ α κ ξ :=
  (uniform_of_nine hν hn W Y hk hA hC hγ hc hH p).prices hν hk hA hp hξ hξ' hη hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
