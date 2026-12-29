module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Affine
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Move

/-! A nonnegative affine two-leg reading cannot retain a linear part.
Shrink the configuration while the two comparison centers stay fixed.
Both extremal readings are nonnegative on the punctured translation ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Thermal.Dose.Neutral
open Thermal.Dose.Neutral.Dipole (plain shift lower_trace)
open Thermal.Dose.Neutral.Fourier (cosine charge)
open Stress.Multiple.Expansion.Window (moves connected_ball good_move)
variable {v w : Point 2} {z : Config 2 2}

def PairPositive (x : Magnetic K Δ) : Prop :=
  ∀ z : Config 2 2, Good z → 0 ≤ ⟪x,plain K Δ z⟫_ℝ

private theorem scale_plain (h : Geometry K Δ) (hx : Eigen (magneticExtension K) Δ d x)
    {a : ℝ} (ha : UnitRadius a) (hz : Good z) :
    a^(2*Δ) * ⟪x,plain K Δ (a • z)⟫_ℝ = a^d * ⟪x,plain K Δ z⟫_ℝ := by
  have ht := flow_symm h.conformal h.bounded ha x (plain K Δ z)
  rw [hx _ ha,real_inner_smul_left,plain,map_add,
    flow_state h.conformal h.bounded ha _ hz,flow_state h.conformal h.bounded ha _ hz,
    ← smul_add,real_inner_smul_right,energy_eq _ _ ha.1] at ht
  simpa only [Nat.cast_ofNat,plain] using ht.symm

private theorem centered_good (hv : v ≠ 0) (hr : radius v < 1/3) :
    Good (![v,-v] : Config 2 2) := by
  refine ⟨Matrix.injective_pair_iff_ne.mpr ?_,?_,?_⟩
  · intro h'
    have hn : (2:ℝ) • v = 0 := by rw [two_smul,← sub_neg_eq_add,← h',sub_self]
    exact smul_ne_zero two_ne_zero hv hn
  · intro i
    fin_cases i <;> simp [hv]
  intro i
  fin_cases i
  · exact hr.trans (by norm_num : (1:ℝ)/3 < 1)
  exact (radius_neg v).trans_lt (hr.trans (by norm_num : (1:ℝ)/3 < 1))

private theorem shifted_good (hv : v ≠ 0) (hr : radius v < 1/3)
    (hs : ‖w‖ < 1/3) (hw : radius v < radius w) :
    Good (shift ![v,-v] w) := by
  refine good_move (centered_good hv hr) (fun i => ?_) ⟨?_,?_⟩
  · fin_cases i
    · exact hr
    exact (radius_neg v).trans_lt hr
  · simpa only [Metric.mem_ball,dist_zero_right] using hs
  rintro ⟨i,hi⟩
  rw [← hi,radius_neg] at hw
  fin_cases i <;> simp [radius_neg] at hw

private theorem scaled_shift (a : ℝ) (v w : Point 2) :
    a • shift ![v,-v] w = shift ![a • v,-(a • v)] (a • w) := by
  funext i
  fin_cases i <;> simp [shift,smul_add]

private theorem bound_shift (h : Geometry K Δ) (hf : Channel.Floor K Δ e)
    (he : 1 ≤ e) (hd : d < 3) (hx : Eigen (magneticExtension K) Δ d x)
    (hp : PairPositive x) (hv : v ≠ 0) (hr : radius v < 1/3) (hs : ‖w‖ < 1/3)
    (hg : Good (shift ![v,-v] w)) {a : ℝ} (ha : UnitRadius a)
    (hw : a * radius v < radius w) :
    |⟪x,plain K Δ (shift ![v,-v] w)⟫_ℝ - ⟪x,plain K Δ ![v,-v]⟫_ℝ| ≤
      a * ⟪x,plain K Δ ![v,-v]⟫_ℝ := by
  have h₀ := centered_good hv hr
  have h₁ := scale_plain h hx ha hg
  have h₂ := scale_plain h hx ha h₀
  have h₃ := hg.shrink ha.1 ha.2
  rw [scaled_shift] at h₁ h₃
  rw [show a • (![v,-v] : Config 2 2) = ![a • v,-(a • v)] by
    funext i; fin_cases i <;> simp] at h₂
  have h₄ := smul_ne_zero ha.1.ne' hv
  have h₅ : radius (a • v) < 1/3 := by
    rw [radius_smul ha.1.le]
    exact (mul_le_of_le_one_left (radius_pos hv).le ha.2).trans_lt hr
  have h₆ : radius (a • v) < radius w := (radius_smul ha.1.le v).trans_lt hw
  obtain ⟨L,hL⟩ := affine h hf he hd hx.band h₄ h₅
  have hi := shifted_good h₄ h₅ hs h₆
  have hj := shifted_good h₄ h₅ (w := -w) (by rwa [norm_neg]) (by rwa [radius_neg])
  have hu := hp _ hi
  have hl := hp _ hj
  rw [hL w hs hi] at hu
  rw [hL (-w) (by rwa [norm_neg]) hj,map_neg] at hl
  have hL' : |L w| ≤ ⟪x,plain K Δ ![a • v,-(a • v)]⟫_ℝ :=
    abs_le.mpr ⟨by linarith only [hu],by linarith only [hl]⟩
  have hs' : ‖a • w‖ < 1/3 := by
    rw [norm_smul_of_nonneg ha.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt hs
  rw [hL _ hs' h₃,map_smul,smul_eq_mul] at h₁
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos ha.1 d)
  rw [← abs_of_pos (Real.rpow_pos_of_pos ha.1 d),← abs_mul,abs_of_pos
    (Real.rpow_pos_of_pos ha.1 d),mul_sub,← h₁,← h₂,mul_left_comm (a^d) a,
    ← h₂,mul_add,add_sub_cancel_left,abs_mul,abs_mul,
    abs_of_pos (Real.rpow_pos_of_pos ha.1 _),abs_of_pos ha.1,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL'
    (Real.rpow_nonneg ha.1.le _)) ha.1.le

theorem centered (h : Geometry K Δ) (hf : Channel.Floor K Δ e)
    (he : 1 ≤ e) (hd : d < 3) (hx : Eigen (magneticExtension K) Δ d x)
    (hp : PairPositive x) (hv : v ≠ 0) (hr : radius v < 1/3) (hs : ‖w‖ < 1/3)
    (hg : Good (shift ![v,-v] w)) :
    ⟪x,plain K Δ (shift ![v,-v] w)⟫_ℝ = ⟪x,plain K Δ ![v,-v]⟫_ℝ := by
  by_cases hw : w = 0
  · rw [hw,show shift ![v,-v] 0 = ![v,-v] by funext i; exact add_zero _]
  have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hl := (ht.mul_const (radius v)).eventually_lt_const
    (by rw [zero_mul]; exact radius_pos hw : (0:ℝ) * radius v < radius w)
  have hu := ht.mul_const ⟪x,plain K Δ ![v,-v]⟫_ℝ
  rw [zero_mul] at hu
  apply sub_eq_zero.mp
  apply abs_nonpos_iff.mp
  refine ge_of_tendsto hu ?_
  filter_upwards [hl,Ioc_mem_nhdsGT zero_lt_one] with a ha ha'
  exact bound_shift h hf he hd hx hp hv hr hs hg ha' ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
