module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Avoid
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Parity

/-! The factorial ratio for the exposed loops equals a product of local
radius moments. This holds with either zero or two external labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop

open Bridge.Orientation StatisticalMechanics.PhaseDiagram XY

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "B" => List (I × I)

theorem halfFact_ratio (n k : ℕ) :
    halfFact (n + 2*k) *
      (∏ j ∈ Finset.range k, 2 * ((j:ℝ)+1) / (n + 2 * ((j:ℝ)+1))) =
        halfFact (2*k) * halfFact n := by
  induction k with
  | zero => simp [halfFact]
  | succ k ih =>
    have hF (m : ℕ) : halfFact (m+2) = ((m : ℝ)+2) / 2 * halfFact m := by rw [halfFact]
    rw [Nat.mul_succ,← Nat.add_assoc,hF (n+2*k),hF (2*k),Finset.prod_range_succ]
    push_cast
    have he : (n:ℝ) + 2*k + 2 = n + 2*(k+1) := by ring
    rw [he]
    field_simp
    exact ih

theorem degreeNat_even {d : B} (h : orient d 1 ≠ 0) (v : I) :
    ∃ m : ℕ, degreeNat v d = 2*m := by
  obtain ⟨m,hm⟩ := degree_even d v h
  refine ⟨m,?_⟩
  exact_mod_cast (degreeNat_cast v d).trans hm

theorem slots_factor {l d r : B} (h : Division l d r) (hd : orient d 1 ≠ 0)
    (y : I) (ends : List I) :
    slots l ends * factor y d r ends = off y r ends * (slots d [] * slots r ends) := by
  unfold factor off
  split
  · rw [one_mul,slots,slots,slots,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    obtain ⟨m,hm⟩ := degreeNat_even hd v
    have he : incidence l ends v = incidence r ends v + 2*m := by
      rw [incidence,h.degree,hm,incidence]
      omega
    have h₀ : incidence d [] v = 2*m := by simp [incidence,hm]
    rw [he,h₀,hm,Nat.mul_div_cancel_left _ (by decide : 0 < 2),← degreeNat_cast,
      ← Nat.cast_add]
    exact halfFact_ratio _ _
  · rw [mul_zero,zero_mul]

theorem slots_disc {l d r : B} (h : Division l d r) (y : I) (ends : List I) :
    slots l ends * (disc y d * factor y d r ends) =
      closed y d * (off y r ends * slots r ends) := by
  by_cases hd : disc y d = 0
  · have h₀ := (div_eq_zero_iff.mp hd).resolve_right (slots_positive d []).ne'
    rw [hd,h₀,zero_mul,zero_mul,mul_zero]
  rw [mul_left_comm,slots_factor h (disc_support y d hd),disc]
  field_simp [(slots_positive d []).ne']

theorem orient_split (y : I) (l : B) :
    orient l 1 = split l (fun d r => disc y d * factor y d r [] * orient r 1) := by
  apply mul_left_cancel₀ (slots_positive l []).ne'
  change vac l = _
  rw [vac_split y,← split_mul]
  refine split_congr l fun d r h => ?_
  rw [← mul_assoc,slots_disc h]
  by_cases he : degreeNat y r = 0 <;> simp [residual,off,vac,he,mul_assoc]

theorem trail_avoid_split (y : I) (l : B) (a b : I) (f : List I → ℝ) :
    trail l a b (avoid y f) =
      split l (fun d r => disc y d * factor y d r [a,b] * trail r a b f) := by
  apply mul_left_cancel₀ (slots_positive l [a,b]).ne'
  change marked l a b (avoid y f) = _
  rw [marked_avoid_split,← split_mul]
  refine split_congr l fun d r h => ?_
  rw [← mul_assoc,slots_disc h,remainder,marked]
  ring

theorem miss (y : I) (l : B) (a b : I) :
    orient l (evaluation a / evaluation b) - orient l (evaluation a * evaluation b /
      evaluation y ^ 2) =
      split l (fun d r => disc y d * factor y d r [a,b] *
        orient r (evaluation a / evaluation b)) := by
  rw [← trail_total,← trail_hit,← trail_sub]
  have he : (fun t => 1 - hit y t) = avoid y (fun _ => 1) := by
    funext t
    unfold avoid hit
    split <;> simp
  rw [he,trail_avoid_split]
  simp_rw [trail_total]

theorem visit_miss (y : I) (l : B) (a b x : I) :
    orient l (evaluation a * evaluation b / evaluation x ^ 2) -
      trail l a b (fun t => hit x t * hit y t) =
      split l (fun d r => disc y d * factor y d r [a,b] *
        orient r (evaluation a * evaluation b / evaluation x ^ 2)) := by
  rw [← trail_hit,← trail_sub]
  have he : (fun t => hit x t - hit x t * hit y t) = avoid y (hit x) := by
    funext t
    unfold avoid hit
    split_ifs <;> simp
  rw [he,trail_avoid_split]
  simp_rw [trail_hit]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop
end
