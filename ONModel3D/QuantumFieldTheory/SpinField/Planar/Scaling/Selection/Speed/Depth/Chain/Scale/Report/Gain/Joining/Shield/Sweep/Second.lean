module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep.Status
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Count every eligible disclosure of the second kind.
The exponential penalty for each actual hit compensates the growth
for a disclosure. Its eligible locations are fixed in advance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep

open Finset Function
open scoped Classical

variable {T : Type} {s : State T} {i : T} {θ : ℝ} {W : State T → ℝ}

open Real (exp)

def exposed (m : Status) : Prop := m = .second ∨ m = .hit

def toll (θ : ℝ) (m : Status) :=
  (if exposed m then θ/16 else 0) - (if m = .hit then 1 else 0)

def bulk (B : Finset T) (θ c : ℝ) (s : State T) :=
  exp (c + ∑ i ∈ B, toll θ (s i))

variable {B : Finset T} {c : ℝ}

theorem bulk_total (B : Finset T) (s : State T) (θ c : ℝ) :
    bulk B θ c s = exp (c + (((B.filter fun i => exposed (s i)).card:ℝ)*(θ/16) -
      ((B.filter fun i => s i = .hit).card:ℝ))) := by
  simp only [bulk,toll,sum_sub_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

theorem bulk_start (B : Finset T) (θ c : ℝ) :
    bulk B θ c (start T) = exp c := by
  simp [bulk,toll,start,exposed]

theorem bulk_update (hi : s i = .fresh) (m : Status) :
    bulk B θ c (update s i m) =
      bulk B θ c s * (if i ∈ B then exp (toll θ m) else 1) := by
  by_cases hb : i ∈ B
  · have he : (∑ j ∈ B, toll θ (update s i m j)) =
        (∑ j ∈ B, toll θ (s j)) + toll θ m := by
      rw [← add_sum_erase _ _ hb,← add_sum_erase B (fun j => toll θ (s j)) hb,hi,update_self]
      have hz : toll θ .fresh = 0 := by simp [toll,exposed]
      rw [hz,zero_add,add_comm _ (toll θ m)]
      exact congrArg (toll θ m + ·) (sum_congr rfl fun _ h => by
        rw [update_of_ne (mem_erase.mp h).1])
    rw [bulk,bulk,he,← add_assoc,Real.exp_add,ite_eq_left hb]
  rw [ite_eq_right hb,mul_one,bulk,bulk]
  exact congrArg (fun v => exp (c+v)) (sum_congr rfl fun _ h => by
    rw [update_of_ne (ne_of_mem_of_not_mem h hb)])

theorem bulk_plain (hi : s i = .fresh) {m : Status} (hm : m = .first ∨ m = .agree) :
    bulk B θ c (update s i m) = bulk B θ c s := by
  rw [bulk_update hi]
  rcases hm with rfl|rfl <;> simp [toll,exposed]

private theorem unit_price (hθ : 0 ≤ θ) :
    exp (θ/16) - (exp (θ/16) - exp (θ/16-1)) * (θ/4) ≤ 1 := by
  have ht : exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have hx : 1 - (1-exp (-1))*(θ/4) ≤ exp (-(θ/16)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [hθ,mul_le_mul_of_nonneg_right ht hθ]
  calc
    _ = exp (θ/16) * (1 - (1-exp (-1))*(θ/4)) := by rw [sub_eq_add_neg (θ/16) 1,Real.exp_add]; ring
    _ ≤ exp (θ/16) * exp (-(θ/16)) := mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]

theorem bulk_control (hθ : 0 ≤ θ) (B : Finset T) (c : ℝ) :
    Control θ (bulk B θ c) := by
  have hs : toll θ .second = θ/16 := by simp [toll,exposed]
  have hh : toll θ .hit = θ/16-1 := by simp [toll,exposed]
  have hp (s : State T) : 0 ≤ bulk B θ c s := (Real.exp_pos _).le
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro s i hi
    rw [bulk_plain hi (.inr rfl),bulk_plain hi (.inl rfl)]
  · intro s i hi
    rw [bulk_plain hi (.inr rfl),bulk_plain hi (.inl rfl),sub_self,zero_mul,add_zero]
  · intro s i hi
    rw [bulk_update hi,bulk_update hi,hs,hh]
    refine mul_le_mul_of_nonneg_left ?_ (hp s)
    split
    · exact Real.exp_le_exp.mpr (by linarith)
    exact le_rfl
  intro s i hi
  rw [bulk_update hi,bulk_update hi,hs,hh]
  by_cases hb : i ∈ B
  · rw [ite_eq_left hb,ite_eq_left hb]
    linarith only [mul_le_mul_of_nonneg_left (unit_price hθ) (hp s)]
  rw [ite_eq_right hb,ite_eq_right hb,mul_one,sub_self,zero_mul,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Sweep
end
