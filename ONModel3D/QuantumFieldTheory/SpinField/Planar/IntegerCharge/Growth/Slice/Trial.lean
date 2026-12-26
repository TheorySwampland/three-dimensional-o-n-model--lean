module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice.Definition

/-! The short-interval experiment needs a lower bound on the probe
only at the endpoint under consideration. The same slope condition
is kept when passing from the two moment estimates to the trial. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice

open History Filter MeasureTheory NonGaussian
open NonGaussian.Bridge NonGaussian.Height NonGaussian.Height.Short
open NonGaussian.Height.Crossing NonGaussian.Height.Local
open Bridge.Prediction (region)
open Relative (points)
open Relative.Probe (points_in frame frame_inside)

variable {ν : State}

private theorem moments_of_lower (hν : IsFreeBoundaryState betaChi ν)
    (hl : ∃ (L : ℕ) (c : ℝ), 16 ≤ L ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      Height.Local.outerRecord ν i → History.short ν i → Relative.Probe.Lower ν (23/8) i L c) :
    ∃ (M : ℕ) (d c C : ℝ), 9 ≤ M ∧ 0 < d ∧ 0 < c ∧ 0 < C ∧ c^2/(4*C) ≤ 1 ∧
      ∀ᶠ i : ℕ in atTop, Height.Local.outerRecord ν i → History.short ν i →
        Moments ν (23/8) d c C M i := by
  obtain ⟨H,hH⟩ := Prediction.shrink hν
  obtain ⟨U,hu,he⟩ := Relative.Probe.frame_bound hν
    (by norm_num : (0:ℝ) ≤ 23/8) (by norm_num)
  obtain ⟨L,h,hL,hh,hp⟩ := hl
  obtain ⟨d,hd,hd'⟩ := Height.Local.mean hν
  let M := max (H*16) L
  let c := d*h/(2*NearLeg.factor)
  have hM : 9 ≤ M := by unfold M; omega
  have hc : 0 < c := div_pos (mul_pos hd hh) (mul_pos zero_lt_two NearLeg.factor_pos)
  let C := U * (1/d) + c^2
  have hC : 0 < C := by unfold C; positivity
  have hu' : 0 < U * (1/d) := by positivity
  refine ⟨M,d,c,C,hM,hd,hc,hC,(div_le_one (by positivity)).mpr ?_,?_⟩
  · unfold C
    linarith only [hu',sq_nonneg c]
  filter_upwards [eventually_ge_atTop 1,hp,hd'] with n hn hp' hm
  intro hr hs Ω p z A hi ha f a
  let Y := marks Ω f n z
  have ha' : points A ⊆ frame z n := ha.le.trans ((parent_sub n z).trans (frame_inside z n))
  have h8 := hi.mono (Nat.mul_le_mul_right (2^n) (show 8 ≤ M by omega))
  have hy : points Y ⊆ region z (8*2^n) := (marks_eq (e := f) h8.inside).le.trans (front_sub ..)
  have hy' := hy.trans (frame_inside ..)
  obtain ⟨hsub,hfr⟩ := hi.frame hH hν (le_max_left ..)
  have hrow := hm hr hi.upper hfr
  have ht := hrow.total hd ha' (cell_card ha) a
  refine ⟨fun y h => h8.clean y (hy ((points_in Y).mpr h)),
    Short.first hν (by omega) (le_max_right ..) hi ha hn (hp' hr hs) hd hrow f a,?_,?_⟩
  · refine (he hi.origin hi.nonneg hi.upper hsub hfr ha' hy' a).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => response_nonneg _ _ _ _),
      ← ENNReal.ofReal_mul hC.le]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_left ht hu.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => response_nonneg ..)
  · exact (Finset.sum_le_sum_of_subset_of_nonneg (frame_subset hy')
      fun _ _ _ => response_nonneg ..).trans ht

theorem trial (hν : IsFreeBoundaryState betaChi ν)
    (hl : ∃ (L : ℕ) (c : ℝ), 16 ≤ L ∧ 0 < c ∧ ∀ᶠ i : ℕ in atTop,
      Height.Local.outerRecord ν i → History.short ν i → Relative.Probe.Lower ν (23/8) i L c) :
    ∃ (M V : ℕ) (c : ℝ), 9 ≤ M ∧ 0 < c ∧ c ≤ 1 ∧
      ∀ K A : ℝ, (M : ℝ) + 1 ≤ K → 0 ≤ A →
        ∀ᶠ k₀ : ℕ in atTop, Slice.Bound ν M V k₀ c K A := by
  obtain ⟨M,d,c,C,hM,_,hc,hC,hc',hm⟩ := moments_of_lower hν hl
  obtain ⟨j,Z,hZ,he⟩ := exchange hν (by norm_num : (0:ℝ) ≤ 23/8) (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp hm
  refine ⟨M,max n j,min (Trial.cost c C) 1,hM,
    lt_min (Trial.cost_spec hc hC hc').1 zero_lt_one,min_le_right ..,?_⟩
  intro K A hK hA
  filter_upwards [ready K A Z d hc] with k₀ hready
  intro Ω N L D k J η δ r l a hL hk hr hδ hsm hΩ hD ha H i hi hv hs hshort
  have hrec := hL.valid _ (List.getElem_mem hi)
  rw [Budget.Segment.Valid,hshort] at hrec
  exact at_index hν hM hc hC hZ hL hk hK hA hr hδ hsm hready hΩ hD ha hi hshort
    (hn _ (le_trans (le_max_left _ _) hv) hrec.2 hs) he (le_trans (le_max_right _ _) hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Growth.Slice
