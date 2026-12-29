module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.VolumeMean
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Convert

/-! On the ring both legs from the charge have the prescribed
separation. The one-leg estimate therefore applies directly, without
paying for any sites in the interior of the ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer

open Filter
open scoped Topology InnerProductSpace

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Relative.Weak
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Threshold (axial boxDensity)
open Qualification (amplitude)
open NearLeg (width)
open scoped ENNReal Classical

variable (θ : Length.Band)
local notation "ν" => XY.freeState θ


open Relative (triangle)
open Critical (slidingConstant slidingConstant_pos)
open Adaptive (ring ring_upper around mem_ring)
variable {Λ : Finset Site} {r : ↥Λ → ℝ}

theorem pair_response_le (h0 : (0:Site) ∈ Λ) {u x : ↥Λ} (hx : 1/4 ≤ Real.sqrt (r x)) :
    Real.sqrt (r u) * (Mark.state θ r h0).pair x.val u.val ≤ 4 * response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x := by
  have hp := (Mark.state θ r h0).nonneg (evaluation x.val / evaluation u.val)
  have he : response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x = Real.sqrt (r u) * Real.sqrt (r x) * (Mark.state θ r h0).pair x.val u.val := by
    rw [response_state θ h0 u x,(Mark.state θ r h0).pair_comm]
  rw [he]
  have hu := Real.sqrt_nonneg (r u)
  have hk : 0 ≤ Real.sqrt (r u) * (Mark.state θ r h0).pair x.val u.val := mul_nonneg hu hp
  nlinarith [mul_le_mul_of_nonneg_left hx hk]

theorem visit_response_le (h0 : (0:Site) ∈ Λ) {u b x : ↥Λ} (hb : 1/4 ≤ Real.sqrt (r b))
    (hx : 1/4 ≤ Real.sqrt (r x)) (hr : 0 ≤ r) :
    Real.sqrt (r u) * (Mark.state θ r h0).visit x.val u.val b.val ≤ 64 * pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u b x := by
  have hp := (Mark.state θ r h0).nonneg (evaluation x.val ^ 2 / (evaluation u.val * evaluation b.val))
  have hx' : 1/16 ≤ r x := by
    have := mul_le_mul hx hx (by norm_num) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (hr x)] at this
    linarith only [this]
  rw [pairResponse_state θ h0]
  have hu := Real.sqrt_nonneg (r u)
  have hk : 0 ≤ Real.sqrt (r u) * (Mark.state θ r h0).visit x.val u.val b.val := mul_nonneg hu hp
  have h1 : 1/4 * (1/16) ≤ Real.sqrt (r b) * r x := mul_le_mul hb hx' (by norm_num) (Real.sqrt_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h1 hk]

theorem near_pad {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ θ : Length.Band, ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ) {x u : ↥Λ}
      {f : Site → Site} {i : ℕ}, 0 ≤ r → r ≤ 1 → f x.val ∈ Λ → ‖f x.val - x.val‖ = (2:ℝ)^i →
      1/4 ≤ Real.sqrt (r x) →
      around (freeGraph (Length.Newton.Contact.nonneg θ) Λ) (ring Λ i) r x * (Real.sqrt (r u) * (Mark.state θ r h0).visit x.val u.val (f x.val)) ≤
        4 * axial (XY.freeState θ) (2^i) * ∑ z ∈ ring Λ i x, pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u z x +
          4 * C * NearLeg.width (XY.freeState θ) ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity (XY.freeState θ) (2^i) * response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x := by
  obtain ⟨Z,hz,hrow⟩ := Length.Ratio.control hρ hρ'
  let C := 512 * Z * slidingConstant
  have hZ := zero_lt_one.trans_le hz
  have hk := slidingConstant_pos
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro θ Λ r h0 x u f i hr0 hr1 hf hn hx
  set J := Mark.state θ r h0
  have hu := Real.sqrt_nonneg (r u)
  have hxv := Real.sqrt_nonneg (r x)
  have hpad : J.pair x.val (f x.val) ≤ axial (XY.freeState θ) (2^i) :=
    Mark.Label.pair_far θ hr1 h0 x.property hf (by rw [norm_sub_rev,hn]; push_cast; rfl)
  have hterm (z : ↥Λ) (hz : z ∈ ring Λ i x) :
      response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r x z * (Real.sqrt (r u) * J.visit x.val u.val (f x.val)) ≤
        4 * axial (XY.freeState θ) (2^i) * pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u z x +
          Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val *
            (Real.sqrt (r u) * J.pair x.val u.val) := by
    have ht := triangle J x.val u.val (f x.val) z.val
    have hz0 := Real.sqrt_nonneg (r z)
    have hc : 0 ≤ Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left ht hc
    have hv0 := J.nonneg (evaluation x.val ^ 2 / (evaluation u.val * evaluation z.val))
    have hvz : Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) * J.visit x.val u.val z.val ≤
        4 * pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u z x := by
      have e : Real.sqrt (r x) * Real.sqrt (r x) = r x := Real.mul_self_sqrt (hr0 x)
      have hk : 0 ≤ Real.sqrt (r u) * Real.sqrt (r z) * Real.sqrt (r x) * J.visit x.val u.val z.val :=
        mul_nonneg (by positivity) hv0
      calc Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) * J.visit x.val u.val z.val
          = (Real.sqrt (r u) * Real.sqrt (r z) * Real.sqrt (r x) * J.visit x.val u.val z.val) * 1 := by
            ring
        _ ≤ (Real.sqrt (r u) * Real.sqrt (r z) * Real.sqrt (r x) * J.visit x.val u.val z.val) *
              (4 * Real.sqrt (r x)) := mul_le_mul_of_nonneg_left (by linarith only [hx]) hk
        _ = 4 * (Real.sqrt (r u) * Real.sqrt (r z) * (Real.sqrt (r x) * Real.sqrt (r x)) *
              J.visit x.val u.val z.val) := by ring
        _ = 4 * pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u z x := by
            rw [e,pairResponse_state θ h0]
    rw [response_state θ h0]
    have hp0 := J.nonneg (evaluation x.val / evaluation z.val)
    calc Real.sqrt (r x) * Real.sqrt (r z) * J.pair x.val z.val *
          (Real.sqrt (r u) * J.visit x.val u.val (f x.val))
        = Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) *
            (J.visit x.val u.val (f x.val) * J.pair x.val z.val) := by ring
      _ ≤ Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) *
            (J.visit x.val u.val z.val * J.pair x.val (f x.val) +
              J.visit x.val (f x.val) z.val * J.pair x.val u.val) := h1
      _ = Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) * J.visit x.val u.val z.val *
              J.pair x.val (f x.val) +
            Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val *
              (Real.sqrt (r u) * J.pair x.val u.val) := by ring
      _ ≤ 4 * pairResponse (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u z x * axial (XY.freeState θ) (2^i) +
            Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val *
              (Real.sqrt (r u) * J.pair x.val u.val) := by
          refine add_le_add (mul_le_mul hvz hpad (J.nonneg _) ?_) le_rfl
          exact mul_nonneg (by norm_num) (pairResponse_nonneg _ hr0 _ _ _)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hsum
  have hd : 0 < boxDensity (XY.freeState θ) (2^i) := (Length.Return.Active.band θ).A_pos (by positivity)
  have hw := (Length.Return.Active.band θ).width_pos ρ i
  have hsub : ∑ z ∈ ring Λ i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val ≤
      C * NearLeg.width (XY.freeState θ) ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity (XY.freeState θ) (2^i) := by
    have he (z : ↥Λ) (hz : z ∈ ring Λ i x) :
        Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val ≤
          Z * slidingConstant * boxDensity (XY.freeState θ) (2^i) * width (XY.freeState θ) ρ i := by
      have hz1 : Real.sqrt (r z) ≤ 1 := Real.sqrt_le_one.mpr (hr1 z)
      have hx1 : Real.sqrt (r x) ≤ 1 := Real.sqrt_le_one.mpr (hr1 x)
      have hv := Mark.Label.visit_far θ hr1 h0 (hrow θ θ.property i) hZ.le
        x.property hf z.property hn.ge (mem_ring.mp hz).1
      have hv0 := J.nonneg (evaluation x.val ^ 2 / (evaluation (f x.val) * evaluation z.val))
      calc Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val
          ≤ 1 * 1 * J.visit x.val (f x.val) z.val := by gcongr
        _ ≤ _ := by rw [one_mul,one_mul]; exact hv
    refine (Finset.sum_le_card_nsmul _ _ _ he).trans ?_
    rw [nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (ring_upper Λ i x) (by positivity)).trans_eq (by unfold C; ring)
  have hpu := pair_response_le θ h0 (u := u) hx (r := r)
  have hpu0 : 0 ≤ Real.sqrt (r u) * J.pair x.val u.val :=
    mul_nonneg hu (J.nonneg (evaluation x.val / evaluation u.val))
  have hS0 : 0 ≤ ∑ z ∈ ring Λ i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val :=
    Finset.sum_nonneg fun z _ => mul_nonneg (by positivity)
      (J.nonneg (evaluation x.val ^ 2 / (evaluation (f x.val) * evaluation z.val)))
  have hcw : 0 ≤ C * NearLeg.width (XY.freeState θ) ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity (XY.freeState θ) (2^i) :=
    hS0.trans hsub
  refine (le_of_eq ?_).trans (hsum.trans ?_)
  · unfold around; rfl
  refine add_le_add le_rfl ?_
  calc (∑ z ∈ ring Λ i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val) *
        (Real.sqrt (r u) * J.pair x.val u.val)
      ≤ (C * NearLeg.width (XY.freeState θ) ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity (XY.freeState θ) (2^i)) *
          (4 * response (freeGraph (Length.Newton.Contact.nonneg θ) Λ) r u x) :=
        mul_le_mul hsub hpu hpu0 hcw
    _ = _ := by ring
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Layer
end
