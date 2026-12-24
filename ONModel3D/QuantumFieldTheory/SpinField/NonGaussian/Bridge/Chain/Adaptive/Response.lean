module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Tuples

/-! The damaged state and the responses of the residual graph. A response is a
reading of the state times the remaining radii of its labels, so a site whose
pad keeps a fixed part of the axial unit also keeps a fixed part of its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {r : ↥Λ → ℝ}

theorem state_pair (h0 : (0:Site) ∈ Λ) (x y : ↥Λ) :
    (state r h0).pair x.val y.val =
      XY.fourier (freeGraph betaChi_pos.le Λ).charge ((freeGraph betaChi_pos.le Λ).weaken r)
        (evaluation x / evaluation y) := by
  have hx : retract h0 x.val = x := Subtype.ext (retract_val h0 x.property)
  have hy : retract h0 y.val = y := Subtype.ext (retract_val h0 y.property)
  simp only [state,State.pair,State.ofGraph,map_div,relabel_evaluation,hx,hy]

theorem state_visit (h0 : (0:Site) ∈ Λ) (x u b : ↥Λ) :
    (state r h0).visit x.val u.val b.val =
      XY.fourier (freeGraph betaChi_pos.le Λ).charge ((freeGraph betaChi_pos.le Λ).weaken r)
        (evaluation u * evaluation b / evaluation x ^ 2) := by
  have hx : retract h0 x.val = x := Subtype.ext (retract_val h0 x.property)
  have hu : retract h0 u.val = u := Subtype.ext (retract_val h0 u.property)
  have hb : retract h0 b.val = b := Subtype.ext (retract_val h0 b.property)
  simp only [state,State.visit,State.ofGraph,map_div,map_mul,map_pow,relabel_evaluation,hx,hu,hb]
  rw [← Current.fourier_inv,inv_div]

theorem response_state (h0 : (0:Site) ∈ Λ) (x y : ↥Λ) :
    response (freeGraph betaChi_pos.le Λ) r x y =
      Real.sqrt (r x) * Real.sqrt (r y) * (state r h0).pair x.val y.val := by
  rw [state_pair h0,response]

theorem pairResponse_state (h0 : (0:Site) ∈ Λ) (u b x : ↥Λ) :
    pairResponse (freeGraph betaChi_pos.le Λ) r u b x =
      Real.sqrt (r u) * Real.sqrt (r b) * r x * (state r h0).visit x.val u.val b.val := by
  rw [state_visit h0,pairResponse_eq]

/-- A site whose pad keeps a quarter of the axial unit keeps a quarter of its radius. -/
theorem radius_of_pad (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ 1) (h0 : (0:Site) ∈ Λ)
    {x y : ↥Λ} {n : ℕ} (hn : (n:ℝ) ≤ ‖x.val - y.val‖)
    (h : axial ν n / 4 ≤ response (freeGraph betaChi_pos.le Λ) r x y) :
    1/4 ≤ Real.sqrt (r x) ∧ 1/4 ≤ Real.sqrt (r y) ∧ axial ν n / 4 ≤ (state r h0).pair x.val y.val := by
  have hp := pair_far hν hr h0 x.property y.property hn
  have hp0 := (state r h0).nonneg (evaluation x.val / evaluation y.val)
  have hA := Threshold.axial_pos hν n
  have hx1 : Real.sqrt (r x) ≤ 1 := Real.sqrt_le_one.mpr (hr x)
  have hy1 : Real.sqrt (r y) ≤ 1 := Real.sqrt_le_one.mpr (hr y)
  have hx0 := Real.sqrt_nonneg (r x)
  have hy0 := Real.sqrt_nonneg (r y)
  rw [response_state h0] at h
  refine ⟨?_,?_,?_⟩
  · by_contra hc
    push Not at hc
    have : Real.sqrt (r x) * Real.sqrt (r y) * (state r h0).pair x.val y.val < axial ν n / 4 := by
      calc Real.sqrt (r x) * Real.sqrt (r y) * (state r h0).pair x.val y.val
          ≤ Real.sqrt (r x) * 1 * axial ν n := by gcongr
        _ < 1/4 * 1 * axial ν n := by gcongr
        _ = axial ν n / 4 := by ring
    linarith only [this,h]
  · by_contra hc
    push Not at hc
    have : Real.sqrt (r x) * Real.sqrt (r y) * (state r h0).pair x.val y.val < axial ν n / 4 := by
      calc Real.sqrt (r x) * Real.sqrt (r y) * (state r h0).pair x.val y.val
          ≤ 1 * Real.sqrt (r y) * axial ν n := by gcongr
        _ < 1 * (1/4) * axial ν n := by gcongr
        _ = axial ν n / 4 := by ring
    linarith only [this,h]
  · calc axial ν n / 4 ≤ Real.sqrt (r x) * Real.sqrt (r y) * (state r h0).pair x.val y.val := h
      _ ≤ 1 * 1 * (state r h0).pair x.val y.val := by gcongr
      _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
