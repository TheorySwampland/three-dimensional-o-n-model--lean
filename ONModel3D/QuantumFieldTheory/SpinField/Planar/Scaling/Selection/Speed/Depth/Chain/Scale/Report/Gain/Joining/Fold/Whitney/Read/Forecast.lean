module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Evaluate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Scalar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the scalar reference correction from the raw observation. Its test price is paid once, even if the ring has many outcomes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Critical Filter Finset Real WordJet PowerSeries TreeJet
open scoped Classical Topology

variable {A I : Type} {k j : ℕ} {r R t E B H M δ η : ℝ} {u v : Direction}

variable {Ω : Type} [Fintype Ω] [Fintype I]
    {Q Q' : Model Ω} {P : Kernel Ω I}
    {f g : I → Direction} {a b : I → ℝ}

open Exchange (source)
open Wedge (Matches)
variable {J : Type} [Fintype J] {Y : Kernel Ω J} {F G : J → Direction}
    {A₀ : I → ℝ} {z : J → ℝ} {Z : ℝ}

theorem norm_bound (hq : Q.Faithful P k r δ η) (hd : δ ≤ 1) (he : η ≤ 1)
    (hB : 0 ≤ B) (ha : ∀ i, |a i| ≤ B) :
    testNorm k r (Q.law (report P (fun i => C (a i)))) ≤ 3*B := by
  let f := fun i => C (a i)
  have hf (i) : testNorm k r (f i) ≤ B := by
    rw [testNorm,radius_C,realNorm_eq]; exact ha i
  have hm : Q.fare P k r f ≤ B := by
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hf i) (Q.charge_nonneg ..)).trans ?_
    rw [← sum_mul,Q.charge_total,one_mul]
  refine (sub_add_bound _ _ (Q.mean P f)).trans
    ((add_le_add (hq _ _ hB hf) (Q.fare_mean P k r f)).trans ?_)
  linarith only [hm,mul_le_mul_of_nonneg_right hd (Q.fare_nonneg P k r f),
    mul_le_mul_of_nonneg_right he hB]

def label (a : I → ℝ) (z : J → ℝ) (i : J × I) := a i.2 * z i.1

omit [Fintype I] [Fintype J] in
theorem label_le (ha : ∀ i, |a i| ≤ Z) (hz : ∀ i, |z i| ≤ 1) (i : J × I) :
    |label a z i| ≤ Z := by
  rw [label,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hz _)).trans (ha _)

theorem raw_identity (Q : Model Ω) (P : Kernel Ω I) (Y : Kernel Ω J)
    (a : I → ℝ) (u : Direction) (z : J → ℝ) :
    source Q P (fun i => C (a i)*u) Y (fun i => C (z i)) =
      Q.law (report (Y.join P) (fun i => C (label a z i))) * u := by
  rw [source,mul_comm (report P _) (report Y _),report_mul,Q.measured,Q.measured,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [label,map_mul]
  ring

theorem forecast (hR : 1 ≤ R)
    (hY : Q.Faithful Y k (t*R) δ η) (hP : Q.Faithful (Y.join P) k (t*R) δ η)
    (hd : δ ≤ 1) (he : η ≤ 1) (hZ : 0 ≤ Z)
    (hA : ∀ i, |A₀ i| ≤ Z) (hu : testNorm k (t*R) u ≤ M)
    (hF : ∀ i, testNorm k (t*R) (F i) ≤ H)
    (hf : Matches Q Y k (t*R) F (source Q P (fun i => C (A₀ i)*u) Y) E)
    (hz : ∀ i, |z i| ≤ 1) :
    |row Q Y k t ((fun i => value k t (F i))*z) - row Q (Y.join P) k t (label A₀ z)*value k t u| ≤
      loss k R*H + E + (R⁻¹)^(k+1)*(3*Z*M) := by
  have hh := hf (fun i => C (z i)) fun i => by
    rw [testNorm,radius_C,realNorm_eq]
    exact hz i
  rw [raw_identity] at hh
  have h₁ := (bound hR k t _).trans hh
  rw [Read.sub] at h₁
  have h₂ := row_test hR hY hd he hF hz
  have hm := norm_bound hP hd he hZ (label_le hA hz)
  have h₃ := (product hR k t _ u).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hm hu (apply_nonneg ..)
      (by positivity)) (by positivity))
  rw [abs_sub_comm] at h₁ h₂ h₃
  have hh' := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h₂ h₁)) h₃)
  rw [sub_add_sub_cancel,sub_add_sub_cancel] at hh'
  exact hh'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
