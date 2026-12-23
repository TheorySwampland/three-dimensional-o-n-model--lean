module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Joined
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Pass

/-! Choose the short leg and then the cells. After the clock window is fixed, a short leg makes one mark between equal legs almost constant and two marks negligible, so the limiting inequality applies on all fine grids. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open Threshold State State.Arrival Long.Cone.Flow
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α l s C ρ ρ' : ℝ} {v : ℕ → ℕ}
  {ζ g : Space → ℝ}

/-- The centres used on the grid. -/
def centres (τ : ℝ) (N : ℕ) : Finset Site := (box N).filter fun n => ‖grid τ n‖ ≤ 7

/-- The potential of the short leg, near its centre and on the clock window. -/
structure Tight (U ω κ ζ : Space → ℝ) (J j m : ℝ) : Prop where
  high : ∀ y, ω y ≠ 0 → pot U κ y ≤ J
  low : ∀ y, ω y ≠ 0 → j ≤ pot U κ y
  far : ∀ y, ζ y ≠ 0 → pot U κ y ≤ m

theorem weight_total {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1) (N : ℕ) (hg' : ∀ x, g x ≤ 1) :
    (∑ n ∈ centres τ N, g (grid τ n)) * cellMass τ ≤ 1000 * solid := by
  have h := count_near hτ hτ' N (show (0:ℝ) ≤ 7 by norm_num) (0:Space)
  have hw : 0 < cellMass τ := cell_mass hτ
  simp only [zero_sub,norm_neg] at h
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left ?_ hw.le).trans (h.trans_eq (by norm_num))
  rw [centres,Finset.sum_filter]
  refine Finset.sum_le_sum fun n _ => ?_
  split
  · exact hg' _
  · exact le_rfl

theorem Tuned.clock_mass {U : Space → ℝ} (h : Tuned U ζ ρ C) (h1 : pot U ζ 0 = 1) : 0 < ∫ x, ζ x := by
  refine (integral_nonneg h.window.nonneg).lt_of_ne fun h0 => ?_
  have hz : ζ =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg h.window.nonneg h.window.integrable).mp h0.symm
  have : pot U ζ 0 = 0 := integral_eq_zero_of_ae (hz.mono fun x hx => by
    change U (0-x) * ζ x = 0
    rw [hx,Pi.zero_apply,mul_zero])
  linarith

theorem choice (h : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (hα : 0 < α)
    (ht : Tuned (punch (potential α (green ν v))) ζ ρ C) (h1 : pot (punch (potential α (green ν v))) ζ 0 = 1)
    (hl : 1/2 ≤ l) (hρ' : 0 < ρ') (hs : 0 < s) (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1) :
    ∃ r J j m : ℝ, 0 < J ∧ 0 ≤ j ∧ 0 ≤ m ∧ j ≤ J ∧ (1-s)*J ≤ j ∧ m ≤ s*J ∧ Window (tent r) 1 ∧
      ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ N : ℕ,
        Frame ν v (punch (potential α (green ν v))) α l J ρ' (cell τ) (tent r) ζ (tent (r+2*τ)) (tent (r+4*τ))
          (centres τ N) (grid τ) (fun n => g (grid τ n)) ∧
        Tight (punch (potential α (green ν v))) (cell τ) (tent r) ζ J j m := by
  have hU := core_green h hη hη' hα
  have hC := zero_lt_one.trans_le ht.one
  have hso := solid_pos
  have hl₀ : 0 < l := by linarith
  obtain ⟨β,hβ,hβ'⟩ := exists_between (show 0 < min (min (1/4) (s/3)) (ρ'/(1000*solid*12)) by positivity)
  have b₁ := hβ'.trans_le ((min_le_left ..).trans (min_le_left ..))
  have b₂ := hβ'.trans_le ((min_le_left ..).trans (min_le_right (1/4) (s/3)))
  have b₃ := (lt_div_iff₀ (show 0 < 1000*solid*12 by positivity)).mp (hβ'.trans_le (min_le_right (min (1/4) (s/3)) _))
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (show 0 < min s (ρ'/(1000*solid*(8*l*C))) by positivity)
  have t₁ := hθ'.trans_le (min_le_left ..)
  have t₂ := (lt_div_iff₀ (show 0 < 1000*solid*(8*l*C) by positivity)).mp (hθ'.trans_le (min_le_right s _))
  obtain ⟨r₀,hr₀,hfar⟩ := hU.tent_far ht.pos hθ
  let r := min r₀ (1/2)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hr' : r ≤ 1/2 := min_le_right ..
  let J₀ := pot (punch (potential α (green ν v))) (tent r) 0
  have hJ₀ : 0 < J₀ := hU.tent_centre hr
  let J := (1+2*β)*J₀
  let j := (1-β)*J₀
  let m := θ*J₀
  have hJ : 0 < J := by positivity
  have hj : 0 ≤ j := mul_nonneg (by linarith) hJ₀.le
  have hm : 0 ≤ m := by positivity
  have hJJ : J₀ ≤ J := le_mul_of_one_le_left hJ₀.le (by linarith)
  have hjJ : j ≤ J := mul_le_mul_of_nonneg_right (by linarith) hJ₀.le
  have hlow : (1-3*β)*J ≤ j := by
    change (1-3*β)*((1+2*β)*J₀) ≤ (1-β)*J₀
    nlinarith only [hJ₀,mul_nonneg (mul_nonneg hβ.le hβ.le) hJ₀.le]
  have hκ := tent_window r
  have hκ₁ : Window (tent r) 1 := hκ.widen (by linarith)
  refine ⟨r,J,j,m,hJ,hj,hm,hjJ,(mul_le_mul_of_nonneg_right (by linarith) hJ.le).trans hlow,
    (mul_le_mul_of_nonneg_right t₁.le hJ₀.le).trans (mul_le_mul_of_nonneg_left hJJ hs.le),hκ₁,?_⟩
  filter_upwards [hU.tent_near hr hβ,Ioo_mem_nhdsGT (show (0:ℝ) < 1/8 by norm_num)] with τ hn hτ N
  have hτ₀ := hτ.1
  have hτ₁ := hτ.2
  have hw := cell_window hτ₀
  have hw₁ : Window (cell τ) 1 := hw.widen (by linarith)
  have hcm : 0 < cellMass τ := cell_mass hτ₀
  have hin {y : Space} (hy : cell τ y ≠ 0) : ‖y‖ ≤ 2*τ := by
    by_contra! hh
    exact hy (hw.outside y hh)
  have hwide := tent_window (r+4*τ)
  have hhigh (y : Space) (hy : cell τ y ≠ 0) : pot (punch (potential α (green ν v))) (tent (r+4*τ)) y ≤ (1+β)*J₀ :=
    (hn y (hin hy)).2
  have hT : Tight (punch (potential α (green ν v))) (cell τ) (tent r) ζ J j m := by
    refine ⟨fun y hy => ?_,fun y hy => (hn y (hin hy)).1,fun y hy => ?_⟩
    · refine (hU.pot_mono hκ hwide (tent_mono (by linarith)) y).trans ((hhigh y hy).trans ?_)
      exact mul_le_mul_of_nonneg_right (by linarith) hJ₀.le
    · refine hfar r hr (min_le_left ..) y ?_
      by_contra! hh
      exact hy (ht.hollow y hh.le)
  refine ⟨⟨hl,hJ,hw₁,hκ₁,ht.window,(tent_window _).widen (by linarith),hwide.widen (by linarith),?_,fun i _ => hg _,?_,
    ?_,?_,?_,?_,hcm,ht.clock_mass h1,?_⟩,hT⟩
  · exact fun i hi => (Finset.mem_filter.mp hi).2
  · intro x
    refine le_trans (Finset.sum_le_sum fun i _ => mul_le_of_le_one_left (hw.nonneg _) (hg' _)) ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hw.nonneg _).trans
      (cell_sum_le hτ₀ N x)
  · intro u hu w
    refine (tent_move r w (w-u)).trans (tent_mono ?_ _)
    rw [sub_sub_cancel]
    linarith [hin hu]
  · intro z hz y
    refine (tent_move (r+2*τ) y (y+z)).trans (tent_mono ?_ _)
    rw [sub_add_cancel_left,norm_neg]
    linarith [hin hz]
  · have he : α * ∫ x, tent (r+2*τ) x * lift (green ν v) x =
        pot (punch (potential α (green ν v))) (tent (r+2*τ)) 0 := by
      rw [← hU.total_one,← integral_const_mul]
      refine integral_congr_ae ((punch_ae (potential α (green ν v))).mono fun x hx => ?_)
      change α * (tent (r+2*τ) x * lift (green ν v) x) = tent (r+2*τ) x * punch (potential α (green ν v)) x
      rw [hx]
      exact mul_left_comm ..
    have h₀ := (hU.pot_mono (tent_window (r+2*τ)) hwide (tent_mono (by linarith)) 0).trans
      (hn 0 (by rw [norm_zero]; positivity)).2
    rw [lt_div_iff₀' hα,he]
    exact h₀.trans_lt (mul_lt_mul_of_pos_right (by linarith) hJ₀)
  · have hu := hU.joined_upper hα hw₁ hwide hhigh (by positivity)
    refine (mul_le_mul_of_nonneg_left hu zero_le_two).trans_lt ?_
    have hsq : ((1+β)*J₀)^2 < J^2 := pow_lt_pow_left₀ (mul_lt_mul_of_pos_right (by linarith) hJ₀)
      (by positivity) two_ne_zero
    have := mul_lt_mul_of_pos_right hsq (mul_pos (inv_pos.mpr hα) hcm)
    change 2*(α⁻¹*(((1+β)*J₀)^2*cellMass τ)) < 2*J^2/α*cellMass τ
    rw [div_eq_mul_inv]
    linarith only [this]
  · have hterm (i : Site) : (∫ x, shift (grid τ i) (cell τ) x) - 2/(2*J^2/α) *
        (joined (punch (potential α (green ν v))) α [shift (grid τ i) (cell τ)] (shift (grid τ i) (tent r))
            (shift (grid τ i) (tent r)) -
          2*l*joined (punch (potential α (green ν v))) α [shift (grid τ i) (cell τ),shift (grid τ i) ζ]
            (shift (grid τ i) (tent r)) (shift (grid τ i) (tent r))) ≤ cellMass τ * (6*β+4*l*θ*C) := by
      have e₁ := joined_shift (punch (potential α (green ν v))) α [cell τ] (tent r) (tent r) (grid τ i)
      have e₂ := joined_shift (punch (potential α (green ν v))) α [cell τ,ζ] (tent r) (tent r) (grid τ i)
      simp only [List.map_cons,List.map_nil] at e₁ e₂
      rw [e₁,e₂,show ∫ x, shift (grid τ i) (cell τ) x = cellMass τ from
        integral_sub_right_eq_self (cell τ) (grid τ i)]
      have hlo := hU.joined_lower hα hw₁ hκ hj hT.low
      have hup := hU.joined_small hα hw₁ ht.window hκ hT.high hJ.le hm hT.far ht.cap
      have hc : 0 < 2/(2*J^2/α) := by positivity
      have hd := mul_le_mul_of_nonneg_left (sub_le_sub hlo (mul_le_mul_of_nonneg_left hup (show 0 ≤ 2*l by positivity))) hc.le
      refine (sub_le_sub_left hd _).trans ?_
      change cellMass τ - 2/(2*J^2/α) * (α⁻¹*(j^2*cellMass τ) - 2*l*(α⁻¹*(2*(J*(m*C)*cellMass τ)))) ≤ _
      have hj' : 1-3*β ≤ j/J := (le_div_iff₀ hJ).mpr hlow
      have hj₁ : j/J ≤ 1 := (div_le_one hJ).mpr hjJ
      have hm' : m/J ≤ θ := (div_le_iff₀ hJ).mpr (mul_le_mul_of_nonneg_left hJJ hθ.le)
      have hs' : 1-6*β ≤ (j/J)^2 := by nlinarith only [hj',hβ,b₁]
      have he : cellMass τ - 2/(2*J^2/α) * (α⁻¹*(j^2*cellMass τ) - 2*l*(α⁻¹*(2*(J*(m*C)*cellMass τ)))) =
          cellMass τ * (1 - (j/J)^2 + 4*l*(m/J)*C) := by
        field_simp
        ring
      rw [he]
      refine mul_le_mul_of_nonneg_left ?_ hcm.le
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (show 0 ≤ 4*l by positivity)) hC.le
      linarith only [hs',this]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hterm i) (hg _)).trans_lt ?_
    rw [← Finset.sum_mul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (weight_total hτ₀ (by linarith) N hg')
      (show 0 ≤ 6*β+4*l*θ*C by positivity)).trans_lt ?_
    linarith only [b₃,t₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
