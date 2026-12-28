module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Series.History

/-! A single set of exact records passes all fixed enlarged-box
deficit tests. The loss is sparse in every sufficiently late
terminal interval belonging to a price record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment

open Filter NonGaussian Budget StatisticalMechanics.PhaseDiagram
open NonGaussian.Long.Profile (deficitAt Quiet)
open Scaling.Thermal.Length (Band X)
open Scaling.Thermal.Length.Marked.Series (record_regular)
open Region.Sparse (Rare QuietInput)

variable {l : ℕ} {δ a α : ℝ}
local notation "ν" => XY.freeState betaChi
local notation "χ" => dyadicLog (X betaChi)

private theorem fixed_tests (ha : 0 < a) (hα : 0 < α) (hi : QuietInput l δ a α)
    (q : ℕ) :
    Rare l δ a {v | IsRecord χ (1+α) v ∧ ∃ j ≤ q, ∃ k ≤ q,
      1/((q:ℝ)+1) ≤ deficitAt ν (k+1) (v+j)} := by
  obtain ⟨d,ε,hε,hg⟩ := gap q
  let H := (2:ℝ)^((1+α)*d+(1+α))
  refine shift_rare (d := d) ha ?_ (hi H (by unfold H; positivity) ε hε)
  rintro v ⟨hv,j,hj,k,hk,he⟩
  let β : Band := ⟨betaChi,half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩
  exact ⟨record_regular (β := β) (p := 1+α) (by positivity) hv d,hg v j k hj hk he⟩

theorem quiet (ha : 0 < a) (hα : 0 < α) (hi : QuietInput l δ a α) :
    ∃ P : ℕ → Prop, (∀ v, P v → IsRecord χ (1+α) v) ∧ Quiet ν P ∧
      Rare l δ a {v | IsRecord χ (1+α) v ∧ ¬ P v} := by
  obtain ⟨Q,hQ,hq⟩ := avoid _ (fixed_tests ha hα hi)
  refine ⟨fun v => IsRecord χ (1+α) v ∧ Q v,fun _ hv => hv.1,?_,rare_subset hQ ?_⟩
  · intro j k hk ε hε
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨q,hj,hk,he⟩ := ((eventually_ge_atTop j).and ((eventually_ge_atTop k).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const hε))).exists
    filter_upwards [hq q] with v hv hv'
    exact lt_of_not_ge fun h => hv hv'.2 ⟨hv'.1,j,hj,k,hk,he.trans h⟩
  rintro v ⟨hv,h⟩
  exact fun hv' => h ⟨hv,hv'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Segment
