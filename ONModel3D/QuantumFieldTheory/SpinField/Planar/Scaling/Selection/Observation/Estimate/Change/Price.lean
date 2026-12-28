module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Bound

/-! # The tensor window and a time-uniform divergence signal -/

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

variable {ν : Law} {V : ℝ → Raw} {A C γ c H p α κ ξ B : ℝ} {k : ℕ}
    {W : Grid.Window} {Y : Marks}

theorem Interval.tensor_window (h : Interval V α κ ξ) (hξ' : ξ < 1)
    (hv : ∀ᶠ t in atTop, TensorData (V t))
    (hB : ∀ᶠ t in atTop, total (V t) (terminal t) ≤ B) :
    ∀ C : ℝ, 0 < C → ∃ K : ℝ, ∀ᶠ t in atTop, ∀ s : ℝ,
      |s-t| ≤ C * t^ξ → Ward.price₃ (V t) s ≤ K := by
  intro C hC
  obtain ⟨ε,hε,he⟩ := h C hC
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hv.and hB)
  refine ⟨8*(B+1),?_⟩
  filter_upwards [hv,he,late hξ' C,eventually_ge_atTop (2*R),
    eventually_ge_atTop (0:ℝ)] with t ht hb hL ht₀ ht' s hs
  have h₁ : t/2 ≤ s := by linarith only [hL,(abs_le.mp hs).1]
  have hs₀ := (div_nonneg ht' zero_le_two).trans h₁
  obtain ⟨hy,hz⟩ := hR s (by linarith only [ht₀,h₁])
  have hf := (hb s hs).trans (Real.rpow_le_one (reportScale_pos ..).le
    (reportScale_le_one ..) hε.le)
  refine (tensor_price _ hs₀).trans (mul_le_mul_of_nonneg_left
    ((ht.total_triangle hy _).trans (add_le_add hz ?_)) (by norm_num))
  linarith only [hf]

/-- The lower time threshold may be increased without changing the
signal bound or the comparison constants. -/
theorem Uniform.prices (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hξ : 0 < ξ) (hξ' : ξ < 1) (hη : ξ < 1/200 * (α/20) * κ)
    (h : Uniform ν (Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Net.reading W ν Y k) α κ A C γ c H p) :
    let V := fun t => reading (Net.reading W ν Y k) (reportScale α κ) A (terminal t)
    (∀ C : ℝ, 0 < C → ∃ B : ℝ, ∀ᶠ t in atTop, ∀ s : ℝ,
      |s-t| ≤ C * t^ξ → Ward.price₃ (V t) s ≤ B) ∧
    ∃ K : ℝ, ∀ᶠ t₀ : ℝ in atTop,
      (∀ t ≥ t₀, signal V t ≤ K) ∧
      (∀ t ≥ t₀, ∀ i j, IsBoundedObservable (fun σ => V t σ i j)) ∧
      Ward.ChangeBound V t₀ α κ ξ := by
  let V := fun t => reading (Net.reading W ν Y k) (reportScale α κ) A (terminal t)
  have hi := h.interval hν hk hA hp hξ hξ' hη (hr.fixed hp)
  obtain ⟨B,hb⟩ := h.bounded hν hk hA hp hr
  have hv : ∀ᶠ t : ℝ in atTop, TensorData (V t) := by
    filter_upwards [tendsto_terminal.eventually (hp.length.eventually_ge_atTop 4)] with t hℓ
    exact reading_data hν W Y hk hℓ (depth_one hA (reportScale_pos ..) (reportScale_le_one ..))
  have hB := tendsto_terminal.eventually hb
  refine ⟨hi.tensor_window hξ' hv hB,16*B,?_⟩
  filter_upwards [eventually_forall_ge_atTop.mpr
    (hv.and (hB.and (eventually_ge_atTop (0:ℝ))))] with t₀ ht
  exact ⟨fun t h₀ => (divergence_price (V t) (ht t h₀).2.2).trans
    (mul_le_mul_of_nonneg_left (ht t h₀).2.1 (by norm_num)),
    fun t h₀ => (ht t h₀).1.bounded, hi.change hξ hξ' t₀⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
