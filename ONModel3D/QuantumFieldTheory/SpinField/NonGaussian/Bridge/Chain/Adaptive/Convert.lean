module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Response
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Good
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Column.Average
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Window
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Site

/-! The weak-leg prices of good sites as responses of the residual graph. The
radius of a good site and of its pad is bounded below, so a reading of the
damaged state costs at most a fixed factor. The visit of a site with its own pad
is compared with the window around the site by the same-sign triangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Bridge Bridge.Arm Bridge.Occupation Relative.Weak Relative
open StatisticalMechanics.PhaseDiagram XY
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold (axial betaChi_pos)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Λ : Finset Site} {r : ↥Λ → ℝ}

local notation "G" => freeGraph betaChi_pos.le Λ

theorem pair_response_le (h0 : (0:Site) ∈ Λ) {u x : ↥Λ} (hx : 1/4 ≤ Real.sqrt (r x)) :
    Real.sqrt (r u) * (state r h0).pair x.val u.val ≤ 4 * response G r u x := by
  have hp := (state r h0).nonneg (evaluation x.val / evaluation u.val)
  have he : response G r u x = Real.sqrt (r u) * Real.sqrt (r x) * (state r h0).pair x.val u.val := by
    rw [response_state h0 u x,(state r h0).pair_comm]
  rw [he]
  have hu := Real.sqrt_nonneg (r u)
  have hk : 0 ≤ Real.sqrt (r u) * (state r h0).pair x.val u.val := mul_nonneg hu hp
  nlinarith [mul_le_mul_of_nonneg_left hx hk]

theorem visit_response_le (h0 : (0:Site) ∈ Λ) {u b x : ↥Λ} (hb : 1/4 ≤ Real.sqrt (r b))
    (hx : 1/4 ≤ Real.sqrt (r x)) (hr : 0 ≤ r) :
    Real.sqrt (r u) * (state r h0).visit x.val u.val b.val ≤ 64 * pairResponse G r u b x := by
  have hp := (state r h0).nonneg (evaluation x.val ^ 2 / (evaluation u.val * evaluation b.val))
  have hx' : 1/16 ≤ r x := by
    have := mul_le_mul hx hx (by norm_num) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt (hr x)] at this
    linarith only [this]
  rw [pairResponse_state h0]
  have hu := Real.sqrt_nonneg (r u)
  have hk : 0 ≤ Real.sqrt (r u) * (state r h0).visit x.val u.val b.val := mul_nonneg hu hp
  have h1 : 1/4 * (1/16) ≤ Real.sqrt (r b) * r x := mul_le_mul hb hx' (by norm_num) (Real.sqrt_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left h1 hk]

theorem mem_box_of_norm {y : Site} {n : ℕ} (h : ‖y‖ ≤ n) : y ∈ box n := by
  rw [StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  intro j
  have hj := (norm_le_pi_norm y j).trans h
  rw [Int.norm_eq_abs] at hj
  have : (|y j| : ℤ) ≤ n := by exact_mod_cast hj
  exact abs_le.mp this

/-- The visit of a site with its own pad, compared with the ring around the site. -/
theorem near_pad (hν : IsFreeBoundaryState betaChi ν) {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Λ : Finset Site} {r : ↥Λ → ℝ} (h0 : (0:Site) ∈ Λ) {x u : ↥Λ}
      {f : Site → Site} {i : ℕ}, 0 ≤ r → r ≤ 1 → f x.val ∈ Λ → ‖f x.val - x.val‖ = (2:ℝ)^i →
      1/4 ≤ Real.sqrt (r x) →
      around (freeGraph betaChi_pos.le Λ) (ring Λ i) r x * (Real.sqrt (r u) * (state r h0).visit x.val u.val (f x.val)) ≤
        4 * axial ν (2^i) * ∑ z ∈ ring Λ i x, pairResponse (freeGraph betaChi_pos.le Λ) r u z x +
          4 * C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity ν (2^i) * response (freeGraph betaChi_pos.le Λ) r u x := by
  obtain ⟨C,hC,hrow⟩ := local_row hν hρ hρ'
  refine ⟨C,hC,?_⟩
  intro Λ r h0 x u f i hr0 hr1 hf hn hx
  set J := state r h0
  have hu := Real.sqrt_nonneg (r u)
  have hxv := Real.sqrt_nonneg (r x)
  have hpad : J.pair x.val (f x.val) ≤ axial ν (2^i) :=
    pair_far hν hr1 h0 x.property hf (by rw [norm_sub_rev,hn]; push_cast; rfl)
  have hterm (z : ↥Λ) (hz : z ∈ ring Λ i x) :
      response (freeGraph betaChi_pos.le Λ) r x z * (Real.sqrt (r u) * J.visit x.val u.val (f x.val)) ≤
        4 * axial ν (2^i) * pairResponse (freeGraph betaChi_pos.le Λ) r u z x +
          Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val *
            (Real.sqrt (r u) * J.pair x.val u.val) := by
    have ht := triangle J x.val u.val (f x.val) z.val
    have hz0 := Real.sqrt_nonneg (r z)
    have hc : 0 ≤ Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) := by positivity
    have h1 := mul_le_mul_of_nonneg_left ht hc
    have hv0 := J.nonneg (evaluation x.val ^ 2 / (evaluation u.val * evaluation z.val))
    have hvz : Real.sqrt (r u) * (Real.sqrt (r x) * Real.sqrt (r z)) * J.visit x.val u.val z.val ≤
        4 * pairResponse (freeGraph betaChi_pos.le Λ) r u z x := by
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
        _ = 4 * pairResponse (freeGraph betaChi_pos.le Λ) r u z x := by
            rw [e,pairResponse_state h0]
    rw [response_state h0]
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
      _ ≤ 4 * pairResponse (freeGraph betaChi_pos.le Λ) r u z x * axial ν (2^i) +
            Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val *
              (Real.sqrt (r u) * J.pair x.val u.val) := by
          refine add_le_add (mul_le_mul hvz hpad (J.nonneg _) ?_) le_rfl
          exact mul_nonneg (by norm_num) (pairResponse_nonneg _ hr0 _ _ _)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at hsum
  have hrow' := hrow i x.val (f x.val) (le_of_eq hn.symm) (by rw [hn]; linarith only [pow_pos (two_pos (α := ℝ)) i])
  have hsub : ∑ z ∈ ring Λ i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val ≤
      ∑ y ∈ (box (2*2^i)).image (fun y => x.val + y), Bridge.fourPoint ν x.val x.val (f x.val) y := by
    have hmap : ∑ z ∈ ring Λ i x, Bridge.fourPoint ν x.val x.val (f x.val) z.val =
        ∑ y ∈ (ring Λ i x).map ⟨Subtype.val,Subtype.val_injective⟩,
          Bridge.fourPoint ν x.val x.val (f x.val) y := by
      rw [Finset.sum_map]; rfl
    refine (Finset.sum_le_sum fun z _ => ?_).trans (hmap.le.trans ?_)
    · have hz1 : Real.sqrt (r z) ≤ 1 := Real.sqrt_le_one.mpr (hr1 z)
      have hx1 : Real.sqrt (r x) ≤ 1 := Real.sqrt_le_one.mpr (hr1 x)
      have hv := visit_full hν hr1 h0 x.property hf z.property
      have hv0 := J.nonneg (evaluation x.val ^ 2 / (evaluation (f x.val) * evaluation z.val))
      calc Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val
          ≤ 1 * 1 * J.visit x.val (f x.val) z.val := by gcongr
        _ ≤ _ := by rw [one_mul,one_mul]; exact hv
    · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => fourPoint_sign hν _ _ _
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hy
      rw [Finset.mem_image]
      refine ⟨z.val - x.val,mem_box_of_norm ?_,by simp⟩
      have := (mem_ring.mp hz).2
      push_cast
      exact this
  have hpu := pair_response_le h0 (u := u) hx (r := r)
  have hpu0 : 0 ≤ Real.sqrt (r u) * J.pair x.val u.val :=
    mul_nonneg hu (J.nonneg (evaluation x.val / evaluation u.val))
  have hS0 : 0 ≤ ∑ z ∈ ring Λ i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val :=
    Finset.sum_nonneg fun z _ => mul_nonneg (by positivity)
      (J.nonneg (evaluation x.val ^ 2 / (evaluation (f x.val) * evaluation z.val)))
  have hcw : 0 ≤ C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity ν (2^i) :=
    (Finset.sum_nonneg fun y _ => fourPoint_sign hν _ _ _).trans hrow'
  refine (le_of_eq ?_).trans (hsum.trans ?_)
  · unfold around; rfl
  refine add_le_add le_rfl ?_
  calc (∑ z ∈ ring Λ i x, Real.sqrt (r x) * Real.sqrt (r z) * J.visit x.val (f x.val) z.val) *
        (Real.sqrt (r u) * J.pair x.val u.val)
      ≤ (C * NearLeg.width ν ρ i * ((2:ℝ)^i)^3 * Threshold.boxDensity ν (2^i)) *
          (4 * response (freeGraph betaChi_pos.le Λ) r u x) :=
        mul_le_mul (hsub.trans hrow') hpu hpu0 hcw
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
