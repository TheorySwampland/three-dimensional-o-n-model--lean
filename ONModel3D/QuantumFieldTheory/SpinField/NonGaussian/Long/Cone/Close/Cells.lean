module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close.Cover

/-! A finite partition of the terminal window into small cells on which the centre of the potential is frozen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close

open MeasureTheory Set Metric
open Kernel (Space)
open State (Window plateau)

variable {f w : Space → ℝ} {κ δ : ℝ} {n : ℕ} {T : Finset Space} {b c : Space}

/-- A cone of height one and radius δ. -/
def bump (δ : ℝ) (c b : Space) : ℝ := max 0 (1-‖b-c‖/δ)

/-- The cones divided by their sum, where that sum is at least one half. -/
def piece (T : Finset Space) (δ : ℝ) (c b : Space) : ℝ :=
  bump δ c b / max (∑ a ∈ T, bump δ a b) (1/2)

theorem bump_nonneg (δ : ℝ) (c b : Space) : 0 ≤ bump δ c b := le_max_left _ _

theorem bump_continuous (δ : ℝ) (c : Space) : Continuous (bump δ c) := by
  unfold bump
  fun_prop

theorem piece_ne (hδ : 0 < δ) (h : piece T δ c b ≠ 0) : ‖b-c‖ < δ := by
  by_contra! hn
  refine h ?_
  rw [piece,bump,max_eq_left (sub_nonpos.mpr ((one_le_div hδ).mpr hn)),zero_div]

theorem sum_pos (T : Finset Space) (δ : ℝ) (b : Space) :
    0 < max (∑ a ∈ T, bump δ a b) (1/2) := (by norm_num : (0:ℝ) < 1/2).trans_le (le_max_right _ _)

theorem piece_nonneg (T : Finset Space) (δ : ℝ) (c b : Space) : 0 ≤ piece T δ c b :=
  div_nonneg (bump_nonneg δ c b) (sum_pos T δ b).le

theorem piece_window (hδ : 0 < δ) (hδ' : δ ≤ 1) (hc : ‖c‖ ≤ 5) : Window (piece T δ c) 7 := by
  refine ⟨?_,piece_nonneg T δ c,fun b hb => ?_⟩
  · exact (bump_continuous δ c).div ((continuous_finsetSum _ fun a _ => bump_continuous δ a).max
      continuous_const) fun b => (sum_pos T δ b).ne'
  · by_contra hn
    linarith [piece_ne hδ hn,norm_sub_norm_le b c]

theorem piece_sum (T : Finset Space) (δ : ℝ) (b : Space) :
    ∑ c ∈ T, piece T δ c b = (∑ a ∈ T, bump δ a b) / max (∑ a ∈ T, bump δ a b) (1/2) :=
  (Finset.sum_div _ _ _).symm

theorem piece_total (T : Finset Space) (δ : ℝ) (b : Space) : ∑ c ∈ T, piece T δ c b ≤ 1 := by
  rw [piece_sum]
  exact (div_le_one (sum_pos T δ b)).mpr (le_max_left _ _)

/-- Freeze all centres up to a prescribed multiple of the major window. -/
theorem exists_cells (hf : Window f 5) (hw : Window w 2) (n : ℕ) :
    ∃ g : Space → ℝ, Continuous g ∧ ∀ κ : ℝ, 0 < κ →
      ∃ (T : Finset Space) (χ : Space → Space → ℝ), Cells f w g (bound g w) n κ T χ := by
  let g (b : Space) : ℝ := f b ^ (((n+1:ℕ):ℝ)⁻¹)
  have hj : (((n+1:ℕ):ℝ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero)
  have hg : Continuous g := hf.continuous.rpow_const fun _ => .inr (by positivity)
  have h₀ (b) : 0 ≤ g b := Real.rpow_nonneg (hf.nonneg b) _
  have hz (b : Space) (hb : 5 ≤ ‖b‖) : g b = 0 := by
    change f b ^ _ = 0
    rw [Window.edge hf (by norm_num) hb,Real.zero_rpow hj]
  refine ⟨g,hg,fun κ hκ => ?_⟩
  obtain ⟨ε,hε,hd⟩ := centred_close hg h₀ hz hw hκ
  let δ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨t,ht,hfin,hcov⟩ := (isCompact_closedBall (0:Space) 5).finite_cover_balls (half_pos hδ)
  let T := hfin.toFinset
  have hT {c : Space} (hc : c ∈ T) : ‖c‖ ≤ 5 :=
    mem_closedBall_zero_iff.mp (ht (hfin.mem_toFinset.mp hc))
  refine ⟨T,piece T δ,⟨fun b => ⟨h₀ b,Real.rpow_inv_natCast_pow (hf.nonneg b) n.succ_ne_zero⟩,
    fun c _ => ⟨?_,fun x => (centred_le hg h₀ hz hw c x).1,fun x hx => centred_zero hz hw (.inr hx.le)⟩,
    bound_window hg h₀ hz hw,fun b x => ⟨(centred_le hg h₀ hz hw b x).1,
      (centred_le hg h₀ hz hw b x).2.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))⟩,
    fun c _ b hb => hd b c ((piece_ne hδ hb).trans_le (min_le_left _ _)),
    fun c hc => piece_window hδ (min_le_right _ _) (hT hc),fun b hb => ?_,fun b => ?_⟩⟩
  · exact (centred_continuous hg hw.continuous).comp (continuous_const.prodMk continuous_id)
  · have hn : ‖b‖ ≤ 5 := by
      by_contra! hn
      exact hb (hz b hn.le)
    obtain ⟨c,hc,hcb⟩ := mem_iUnion₂.mp (hcov (mem_closedBall_zero_iff.mpr hn))
    have hl : 1/2 ≤ bump δ c b := by
      refine le_trans ?_ (le_max_right _ _)
      rw [mem_ball,dist_eq_norm] at hcb
      have := (div_le_iff₀ hδ).mpr (show ‖b-c‖ ≤ 1/2*δ by linarith)
      linarith
    have hs := hl.trans (Finset.single_le_sum (f := fun a => bump δ a b)
      (fun a _ => bump_nonneg δ a b) (hfin.mem_toFinset.mpr hc))
    rw [piece_sum,max_eq_left hs,div_self (by linarith)]
  · by_cases hb : ‖b‖ ≤ 6
    · rw [State.plateau_one hb]
      exact piece_total T δ b
    · refine le_trans (le_of_eq (Finset.sum_eq_zero fun c hc => ?_)) (State.plateau_mem 6 b).1
      by_contra hn
      linarith [piece_ne hδ hn,norm_sub_norm_le b c,hT hc,min_le_right ε 1,not_le.mp hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Close
end
