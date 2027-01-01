module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Cost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A separate choice of sign for each retained coefficient detects its full first moment. This permits comparison of two predictors without counting the possible records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge

open Finset Real WordJet PowerSeries TreeJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {Q : Model Ω} {T : Kernel Ω J} {P : Kernel Ω I}
    {k n j : ℕ} {r δ M K χ η : ℝ} {u v : Direction}
    {f g : I → Direction}

def tolerance (k : ℕ) : ℝ := (2*((k:ℝ)+1))⁻¹

theorem tolerance_pos (k : ℕ) : 0 < tolerance k := by unfold tolerance; positivity

theorem coefficient_sign (Q : Model Ω) (P : Kernel Ω I) (f : I → Direction) (n : ℕ) :
    ∃ a : I → ℝ, (∀ i, |a i| = 1) ∧
    ∑ i, Q.charge P i * |coeff n (f i)| =
      |coeff n (Q.mean P (fun i => f i * C (a i)))| := by
  let a (i : I) : ℝ := if 0 ≤ coeff n (f i) then 1 else -1
  have ha (i : I) : |a i| = 1 := by unfold a; split <;> simp
  have he (i : I) : coeff n (f i) * a i = |coeff n (f i)| := by
    unfold a
    split
    · rename_i h
      rw [abs_of_nonneg h,mul_one]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h),mul_neg_one]
  refine ⟨a,ha,?_⟩
  simp only [Model.mean,map_sum,coeff_C_mul,coeff_mul_C,he]
  exact (abs_of_nonneg (sum_nonneg fun _ _ =>
    mul_nonneg (Q.charge_nonneg ..) (abs_nonneg _))).symm

variable {ε : ℝ}

theorem detect_one (hs : Q.Faithful P k r δ η)
    (hM : 0 ≤ M) (hf : ∀ i, testNorm k r (f i) ≤ M)
    (hh : ∀ a : I → ℝ, (∀ i, |a i| = 1) →
      testNorm k r (Q.law (report P (fun i => f i * C (a i)))) ≤ ε)
    (hn : n ≤ k) :
    ∑ i, Q.charge P i * (|coeff n (f i)| * |r|^n) ≤
      ε + (δ * Q.fare P k r f + η*M) := by
  obtain ⟨a,ha,he⟩ := coefficient_sign Q P f n
  let u := fun i => f i * C (a i)
  have hu (i : I) : testNorm k r (u i) = testNorm k r (f i) := by
    unfold u
    rw [mul_comm,test_scale,ha,one_mul]
  have hb := hs u M hM fun i => (hu i).le.trans (hf i)
  have hf' : Q.fare P k r u = Q.fare P k r f := by simp only [Model.fare,hu]
  rw [hf'] at hb
  have hc := coeff_le_radius realNorm k r hn (Q.mean P u)
  rw [realNorm_eq] at hc
  simp only [← mul_assoc,← sum_mul]
  rw [he]
  refine hc.trans ?_
  have ht := map_sub_le_add (testNorm k r) (Q.law (report P u)) (Q.law (report P u) - Q.mean P u)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add (hh a ha) hb)

theorem detect (hs : Q.Faithful P k r (tolerance k) η)
    (hM : 0 ≤ M) (hf : ∀ i, testNorm k r (f i) ≤ M)
    (hh : ∀ a : I → ℝ, (∀ i, |a i| = 1) →
      testNorm k r (Q.law (report P (fun i => f i * C (a i)))) ≤ ε) :
    Q.fare P k r f ≤ 2*((k:ℝ)+1)*(ε+η*M) := by
  have ht : Q.fare P k r f ≤
      ((k:ℝ)+1)*(ε+(tolerance k*Q.fare P k r f+η*M)) := by
    conv_lhs =>
      simp only [Model.fare,testNorm,radius_eq,realNorm_eq,mul_sum]
      rw [sum_comm]
    refine (sum_le_sum fun n hn => detect_one hs hM hf hh
      (Nat.le_of_lt_succ (mem_range.mp hn))).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  have he : ((k:ℝ)+1)*tolerance k = 1/2 := by unfold tolerance; field_simp
  rw [mul_add,mul_add,← mul_assoc,tolerance] at ht
  unfold tolerance at he
  rw [he] at ht
  linarith only [ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge
end
