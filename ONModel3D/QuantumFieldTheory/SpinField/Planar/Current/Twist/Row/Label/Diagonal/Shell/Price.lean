module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Timed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Compare.Ends
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Volume.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Axis.Shell

/-! The endpoint cost for any order of separated marks at a
charge exponent below three. Use the shorter auxiliary radius only
for the endpoints. The charge budget stays at the record radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Scaling.Thermal Scaling.Thermal.Length
open NonGaussian NearLeg XY
open Scaling.Collision.Fusion (A B)
open Critical (pointDecayConstant pointDecayConstant_pos)
open Scaling.Thermal.Length.Ratio
open Occupation (SeparatedCharge)

theorem prices {δ ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 3) (m : ℕ) (hδ : 0 < δ) :
    ∃ d : ℕ, ∃ Q C : ℝ, 0 < Q ∧ 0 < C ∧ ∀ (β : Band) (j : ℕ), d ≤ j →
      let ν := freeState (β:ℝ)
      let s := (2:ℕ)^j
      let T := Q * ((s:ℝ)^ρ * width ν ρ j)^m
      1 ≤ T ∧ ∀ S ⊆ box (s/4), ∀ u ∈ shell s, ∀ v ∈ shell s, δ * s ≤ dist u v →
        spinTwoPoint ν (v-u) ≤ C * A ν s ∧
        ∀ l : ℕ, 1 ≤ l → l ≤ s → SeparatedCharge ν u v S m l
          (T * ((l:ℝ)^(-ρ))^m * (C * A ν s)) := by
  obtain ⟨d,hd⟩ := fraction hδ
  obtain ⟨Z,hZ,hz⟩ := Axis.uniform hρ hρ'
  obtain ⟨Q,hQ,hq⟩ := Ratio.Window.separated_charge hρ m (2^(d+2))
  let C := Z * pointDecayConstant * ((2:ℝ)^(d+4))^3
  have hc := pointDecayConstant_pos
  have hu := zero_lt_one.trans_le hZ
  have hC : 0 < C := by unfold C; positivity
  let e := Critical.Drop.axial (freeState (betaChi / 2)) 1 ^ 2
  have he : 0 < e := sq_pos_of_pos (free_axial_pos (half_pos NonGaussian.Threshold.betaChi_pos) _)
  let Q' := max Q (1 / e^m)
  have hQ' : 0 < Q' := hQ.trans_le (le_max_left ..)
  refine ⟨d+6,Q',C,hQ',hC,?_⟩
  intro β j hj' ν s T
  have hj : d ≤ j := by omega
  have hn := Return.Active.band β
  have hb : e ≤ budget ν ρ j :=
    (show e ≤ B ν 1 from Ratio.floor β.property le_rfl).trans (budget_floor ..)
  have ht : T = Q' * budget ν ρ j ^ m := by
    simp only [T,s,Nat.cast_pow,Nat.cast_two,budget]
  rw [ht]
  constructor
  · exact ((div_le_iff₀ (pow_pos he m)).mp (show 1/e^m ≤ Q' from le_max_right ..)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hb _) hQ'.le)
  intro S hS u hu' v hv' huv
  have hp := Compare.ends hn hZ (hz β) (a := u) (b := v) (i := j-d) (S := S)
    (by omega)
    ((hd j hj).1.trans huv) (fun x hx => by
      rw [dist_comm u, dist_comm v]
      exact ⟨(hd j hj).2.trans (shell_far (hS hx) hu'),
        (hd j hj).2.trans (shell_far (hS hx) hv')⟩)
  have hW : Z * NonGaussian.Threshold.axial ν (2^(j-d-4)) ≤ C * A ν s := by
    have hu₀ := Scaling.Record.Axis.regular_upper hn.regular
      (show 1 ≤ (2:ℕ)^(j-d-4) from one_le_pow₀ one_le_two)
    have hg := Mark.density_shift hn (show d + 4 ≤ j by omega)
    rw [← Nat.sub_sub] at hg
    refine (mul_le_mul_of_nonneg_left hu₀ hu.le).trans ?_
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hc.le) hu.le).trans_eq
      (by unfold C; ring)
  refine ⟨hp.root.trans hW,?_⟩
  intro l hl ht'
  have ha := hq β hp l hl (by
    rw [← pow_add, show d + 2 + (j - d - 2) = j by omega]
    exact ht')
  have h₀ := Ratio.Window.budget_pos hn ρ (j-d-2)
  have h₁ := Ratio.Window.budget_pos hn ρ j
  have h₂ := budget_mono ν ρ (show j-d-2 ≤ j by omega)
  refine (ha.mono ?_).1
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..)
    (pow_le_pow_left₀ h₀.le h₂ m) (by positivity) hQ'.le) (by positivity))
      hW hp.pay (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Diagonal.Shell
end
