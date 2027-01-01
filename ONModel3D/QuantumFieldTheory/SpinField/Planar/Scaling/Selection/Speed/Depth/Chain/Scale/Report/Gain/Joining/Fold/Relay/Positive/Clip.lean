module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Leg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the direct prediction on regular atoms and retain only its
actual constant term on exceptional atoms. A bounded comparison
reading controls the total price of this truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J]
    {k : ℕ} {s M B δ η : ℝ} {u v : Direction}
    {Q : Model Ω} {T : Kernel Ω J} {V : Kernel Ω I}
    {f : I → Direction} {g h : J → Direction}

def cut (k : ℕ) (s B : ℝ) (v : Direction) : Direction :=
  if testNorm k s v ≤ 6*B then v else C (coeff 0 v)

theorem cut_zero (k : ℕ) (s B : ℝ) (v : Direction) :
    coeff 0 (cut k s B v) = coeff 0 v := by
  unfold cut
  split
  · rfl
  rw [coeff_zero_eq_constantCoeff_apply,constantCoeff_C]

theorem cut_bound (hv : |coeff 0 v| ≤ 6*B) (k : ℕ) (s : ℝ) :
    testNorm k s (cut k s B v) ≤ 6*B := by
  unfold cut
  split
  · assumption
  rwa [testNorm,radius_C,realNorm_eq]

theorem cut_error (hu : testNorm k s u ≤ 3*B) (v : Direction) :
    testNorm k s (cut k s B v - v) ≤ 4 * testNorm k s (v-u) := by
  unfold cut
  split
  · rw [sub_self,map_zero]
    exact mul_nonneg (by norm_num) (apply_nonneg ..)
  rename_i hv
  have he := map_add_le_add (testNorm k s) (v-u) u
  rw [sub_add_cancel] at he
  refine (map_sub_le_add ..).trans ?_
  rw [testNorm,radius_C,realNorm_eq]
  linarith only [not_le.mp hv,hu,he,test_constant k s v]

theorem cut_fare (hg : ∀ i, testNorm k s (g i) ≤ 3*B)
    (hd : Q.fare T k s (h-g) ≤ η) :
    Q.fare T k s ((cut k s B ∘ h)-h) ≤ 4*η := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (by norm_num))
  rw [Model.fare,Model.fare,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (cut_error (hg i) _) (Q.charge_nonneg ..)

theorem predict_zero (Q : Model Ω) (T : Kernel Ω J) (V : Kernel Ω I)
    (k : ℕ) (s δ : ℝ) (f : I → Direction) (o : J) :
    coeff 0 (Q.predict T V k s δ f o) = Q.average T V (fun i => coeff 0 (f i)) o := by
  have hd (P : Direction) (hp : coeff 0 P = 1) :
      constantCoeff (TreeJet.clip k s δ P) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact TreeJet.clip_zero hp
  simp only [Model.predict,Model.adjustment,TreeJet.ratio,Model.average,Model.tilt,
    coeff_zero_eq_constantCoeff_apply,map_sum,map_mul,constantCoeff_C,constantCoeff_inv,
    hd _ (Q.density_zero _),inv_one,mul_one]

def reading (Q : Model Ω) (T : Kernel Ω J) (V : Kernel Ω I)
    (k : ℕ) (s δ B : ℝ) (f : I → Direction) :=
  cut k s B ∘ Q.predict T V k s δ f

theorem reading_zero (Q : Model Ω) (T : Kernel Ω J) (V : Kernel Ω I)
    (k : ℕ) (s δ B : ℝ) (f : I → Direction) (o : J) :
    coeff 0 (reading Q T V k s δ B f o) = Q.average T V (fun i => coeff 0 (f i)) o :=
  (cut_zero ..).trans (predict_zero ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
