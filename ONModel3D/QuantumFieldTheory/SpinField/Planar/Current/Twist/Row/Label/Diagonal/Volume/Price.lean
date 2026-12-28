module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Timed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Mark.Price

/-! Five separated marks suffice at the charge exponent 17/8.
The ordinary endpoint price is computed at a fixed fraction of
the record radius, while the charge budget is kept at that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open Filter NonGaussian NearLeg XY
open Scaling.Collision.Fusion (A B)
open Critical (slidingConstant slidingConstant_pos)
open Scaling.Thermal.Length.Ratio
open Occupation (SeparatedCharge)

private theorem fraction {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, ∀ j ≥ d, (2:ℝ)^(j-d) ≤ δ * (↑(2^j:ℕ):ℝ) ∧
      (2:ℝ)^(j-d) ≤ (↑(2^j:ℕ):ℝ) / 2 := by
  let e := min δ (1/2)
  have he : 0 < e := lt_min hδ (by norm_num)
  obtain ⟨d,hd⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_ge_atTop e⁻¹).exists
  refine ⟨d,fun j hj => ?_⟩
  have ht : (2:ℝ)^(j-d) ≤ e * (↑(2^j:ℕ):ℝ) := by
    rw [Nat.cast_pow,Nat.cast_two,
      show (2:ℝ)^j = 2^d * 2^(j-d) by rw [← pow_add,Nat.add_sub_of_le hj], ← mul_assoc]
    exact le_mul_of_one_le_left (by positivity)
      (by rw [mul_comm]; exact (inv_le_iff_one_le_mul₀ he).mp hd)
  exact ⟨ht.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)),
    ht.trans ((mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans_eq (by ring))⟩

theorem prices {δ : ℝ} (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ Q C : ℝ, 0 < Q ∧ 0 < C ∧ ∀ (β : Band) (j : ℕ), d ≤ j →
      let ν := freeState (β:ℝ)
      let s := (2:ℕ)^j
      let T := Q * ((s:ℝ)^Mark.slope * width ν Mark.slope j)^5
      1 ≤ T ∧ ∀ S ⊆ box (s/4), ∀ u ∈ shell s, ∀ v ∈ shell s, δ * s ≤ dist u v →
        spinTwoPoint ν (v-u) ≤ C * A ν s ∧
        ∀ l : ℕ, 1 ≤ l → l ≤ s → SeparatedCharge ν u v S 5 l
          (T * ((l:ℝ)^(-Mark.slope))^5 * (C * A ν s)) := by
  obtain ⟨d,hd⟩ := fraction hδ
  obtain ⟨Z,hZ,hz⟩ := Ratio.Window.uniform Mark.slope_pos.le Mark.slope_lt
  obtain ⟨Q,hQ,hq⟩ := Ratio.Window.separated_charge Mark.slope_pos.le 5 (2^d)
  let C := (factor + Z * slidingConstant) * ((2:ℝ)^d)^3
  have hf := factor_pos
  have hc := slidingConstant_pos
  have hu := zero_lt_one.trans_le hZ
  have hC : 0 < C := by unfold C; positivity
  let e := Critical.Drop.axial (freeState (betaChi / 2)) 1 ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  let Q' := max Q (1 / e^5)
  have hQ' : 0 < Q' := hQ.trans_le (le_max_left ..)
  refine ⟨d,Q',C,hQ',hC,?_⟩
  intro β j hj ν s T
  have hn := Return.Active.band β
  have hb : e ≤ budget ν Mark.slope j :=
    (show e ≤ B ν 1 from Ratio.floor β.property le_rfl).trans (budget_floor ..)
  have ht : T = Q' * budget ν Mark.slope j ^ 5 := by
    simp only [T,s,Nat.cast_pow,Nat.cast_two,budget]
  rw [ht]
  constructor
  · exact ((div_le_iff₀ (pow_pos he 5)).mp (show 1/e^5 ≤ Q' from le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hb _) hQ'.le)
  intro S hS u hu' v hv' huv
  have hp := Mark.ends hn hZ (hz β) (a := u) (b := v) (k := j-d) (S := S)
    ((hd j hj).1.trans huv) (fun x hx => by
      rw [dist_comm u, dist_comm v]
      exact ⟨(hd j hj).2.trans (shell_far (hS hx) hu'),
        (hd j hj).2.trans (shell_far (hS hx) hv')⟩)
  have hW : (factor + Z * slidingConstant) * A ν (2^(j-d)) ≤ C * A ν s := by
    unfold C
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Mark.density_shift hn hj) (by positivity)
  refine ⟨hp.root.trans hW,?_⟩
  intro l hl ht'
  have ha := hq β hp l hl (by rw [← pow_add, Nat.add_sub_of_le hj]; exact ht')
  have h₀ := Ratio.Window.budget_pos hn Mark.slope (j-d)
  have h₁ := Ratio.Window.budget_pos hn Mark.slope j
  have h₂ := budget_mono ν Mark.slope (Nat.sub_le j d)
  refine (ha.mono ?_).1
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..)
    (pow_le_pow_left₀ h₀.le h₂ 5) (by positivity) hQ'.le) (by positivity))
      hW hp.pay (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal
end
