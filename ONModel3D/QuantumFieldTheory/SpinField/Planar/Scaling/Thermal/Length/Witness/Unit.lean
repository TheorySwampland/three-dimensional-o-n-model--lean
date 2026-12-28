module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness.Deficit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Window.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Geometry

/-! At a macroscopic separation, each endpoint of an ordinary
bridge reaching a unit cube costs at most a constant times the
susceptibility density of the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness

open Filter Critical Arrival NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Packing (density density_pos)
open Newton.Contact (nonneg)

variable {N j M : ℕ} {a A : ℝ} {z : Site}

private theorem point (b : Band) (hM : 2 ≤ M*a) (hj : 2 ≤ a*2^j)
    (x : ↥(box N)) (hx : a*2^j ≤ ‖x.val-z‖)
    (u : ↥(box N)) (hu : cube z 1 u) :
    response (freeGraph (Newton.Contact.nonneg b) (box N)) 1 x u ≤
      pointDecayConstant * (M:ℝ)^3 * density b j := by
  have hm : 0 < M := Nat.pos_of_ne_zero fun h => by norm_num [h] at hM
  refine (Arrival.response_le (Newton.Contact.nonneg b) le_rfl _ _).trans
    (Ratio.Window.point_density (Return.Active.band b) (by positivity) hm ?_)
  have hv := mem_box_norm.mp hu
  rw [Nat.cast_one] at hv
  have ht := Linear.triangle x.val u.val z
  rw [norm_sub_rev x.val u.val] at ht
  have he : a*2^j ≤ 2 * ‖u.val - x.val‖ := by linarith only [hj,hx,hv,ht]
  rw [Nat.cast_pow,Nat.cast_two]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg M),
    mul_le_mul_of_nonneg_right hM (show (0:ℝ) ≤ 2^j by positivity)]

private theorem unit_hit (b : Band) (hM : 2 ≤ M*a) (hj : 2 ≤ a*2^j)
    (hf : ∀ v ∈ box 1, z+v ∈ box N)
    (x y : ↥(box N)) (hx : a*2^j ≤ ‖x.val-z‖) (hy : a*2^j ≤ ‖y.val-z‖) :
    hit (Newton.Contact.nonneg b) N 1 z (x.val,y.val) ≤
      ((box 1).card:ℝ) * (pointDecayConstant * (M:ℝ)^3 * density b j)^2 := by
  let G := freeGraph (Newton.Contact.nonneg b) (box N)
  let F := place N z
  let U := pointDecayConstant * (M:ℝ)^3 * density b j
  have hp := pointDecayConstant_pos
  have hd := density_pos (in_band b.property) j
  have hu : 0 ≤ U := by unfold U; positivity
  have h₁ (u : ↥(box N)) (h : cube z 1 u) : ∃ v ∈ box 1, F v = u := by
    refine ⟨u.val-z,h,Subtype.ext ?_⟩
    rw [show F = place N z from rfl,place_eq hf _ h]
    abel
  have h₂ (v : Site) (hv : v ∈ box 1) : response G 1 x (F v) ≤ U := by
    apply point b hM hj _ hx
    rw [cube,show F = place N z from rfl,place_eq hf _ hv,add_sub_cancel_left]
    exact hv
  rw [hit_eq]
  exact (Source.first_row G zero_le_one x y (box 1) F (fun _ _ => rfl) h₁ hu
    (point b hM hj y hy)).trans ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_card_nsmul _ _ _ h₂) hu).trans_eq (by rw [nsmul_eq_mul]; unfold U; ring))

theorem unit_mean (ha : 0 < a) (A : ℝ) :
    ∃ C > (0:ℝ), ∀ᶠ j in atTop, ∀ b : Band, ∀ᶠ N in atTop, ∀ z,
      meanHit (Newton.Contact.nonneg b) a A N 1 j z ^ 2 ≤ C * density b j ^ 4 := by
  obtain ⟨M,hM⟩ := exists_nat_gt (2/a)
  have hm := (div_lt_iff₀ ha).mp hM
  have hn : 0 < M := Nat.pos_of_ne_zero fun h => by norm_num [h] at hm
  have hp := pointDecayConstant_pos
  have hc : 0 < ((box 1).card:ℝ) := by rw [Pressure.box_card]; positivity
  refine ⟨(((box 1).card:ℝ) * (pointDecayConstant * (M:ℝ)^3)^2)^2,by positivity,?_⟩
  have ht := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop ha
  filter_upwards [ht.eventually_ge_atTop 2] with j hj b
  filter_upwards [room a A j 1] with N hN z
  rw [← mul_one (meanHit _ _ _ _ _ _ _ ^ 2)]
  refine meanHit_bound _ zero_le_one (by positivity) fun e he => ?_
  obtain ⟨hx,hy,hf⟩ := hN z e he
  obtain ⟨ha,hb⟩ := (Finset.mem_filter.mp he).2
  have hu := unit_hit b hm.le hj hf ⟨e.1,hx⟩ ⟨e.2,hy⟩ ha.1 hb.1
  rw [mul_one]
  exact (pow_le_pow_left₀ (hit_nonneg _) hu 2).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Witness
