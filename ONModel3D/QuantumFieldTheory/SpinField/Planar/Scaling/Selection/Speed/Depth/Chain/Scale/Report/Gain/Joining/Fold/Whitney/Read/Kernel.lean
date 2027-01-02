module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Control the signed record as a functional on scalar tests. The sum over its observations costs only the number of retained degrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

variable {Ω : Type} [Fintype Ω] [Fintype I]
    {Q Q' : Model Ω} {P : Kernel Ω I}
    {f g : I → Direction} {a b : I → ℝ}

def row (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (t : ℝ) (a : I → ℝ) :=
  value k t (Q.law (report P (fun i => C (a i))))

theorem row_raw (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (t : ℝ) (a : I → ℝ) :
    row Q P k t a = value k t (Q.raw (fun y => ∑ i, P.prob y i * a i)) := by
  simp only [Model.raw,row,map_sum,map_mul]
  rfl

theorem row_sub (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (t : ℝ) (a b : I → ℝ) :
    row Q P k t (a-b) = row Q P k t a-row Q P k t b := by
  rw [row,row,row,← Read.sub]
  simp only [Model.law,report,Pi.sub_apply,map_sub,mul_sub,sum_sub_distrib]

theorem cost (hq : Q.Faithful P k r δ η) (hd : δ ≤ 1) (he : η ≤ 1)
    (hf : ∀ i, testNorm k r (f i) ≤ 1) :
    testNorm k r (Q.law (report P f)) ≤ 3 := by
  have h : Q.fare P k r f ≤ 1 := by
    refine (sum_le_sum fun i _ => mul_le_of_le_one_right (Q.charge_nonneg ..) (hf i)).trans ?_
    exact (Q.charge_total P).le
  refine (sub_add_bound _ _ (Q.mean P f)).trans
    ((add_le_add (hq _ _ zero_le_one hf) (Q.fare_mean P k r f)).trans ?_)
  linarith only [he,h,mul_le_mul_of_nonneg_right hd (Q.fare_nonneg P k r f)]

theorem entries (hq : Q.Faithful P k r δ η) (hd : δ ≤ 1) (he : η ≤ 1) :
    ∑ i, testNorm k r (C (Q.charge P i)*Q.tilt P i) ≤ ((k:ℝ)+1)*3 := by
  refine Exchange.signed_sum _ fun a ha => ?_
  rw [← Q.measured]
  exact cost hq hd he ha

theorem row_scale (Q : Model Ω) (P : Kernel Ω I) (k : ℕ) (t s : ℝ) (a : I → ℝ) :
    row Q P k t (fun i => s*a i) = s*row Q P k t a := by
  rw [row,row,← scalar]
  simp only [Model.law,report,map_mul,mul_sum]
  exact congrArg (value k t) (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

def Similar (Q Q' : Model Ω) (P : Kernel Ω I) (k : ℕ) (t E : ℝ) : Prop :=
  ∀ a : I → ℝ, (∀ i, |a i| ≤ 1) → |row Q P k t a - row Q' P k t a| ≤ E

theorem Similar.scale (h : Similar Q Q' P k t E) (hB : 0 < B) (ha : ∀ i, |a i| ≤ B) :
    |row Q P k t a - row Q' P k t a| ≤ B*E := by
  have he : a = fun i => B*(a i/B) := by
    funext i
    rw [mul_div_cancel₀ _ hB.ne']
  rw [he,row_scale,row_scale,← mul_sub,abs_mul,abs_of_pos hB]
  exact mul_le_mul_of_nonneg_left (h _ (fun i => by
    rw [abs_div,abs_of_pos hB]
    exact (div_le_one hB).mpr (ha i))) hB.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
