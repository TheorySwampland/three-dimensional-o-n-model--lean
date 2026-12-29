module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Contact.Norm
import Mathlib.Tactic.Linarith

/-! A single contact coefficient multiplies the dilation weight or the
first time moment as appropriate. Its choice does not depend on the
spin labels, the exterior scale, the word or its cardinality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole

open Critical NonGaussian QFTInfra.Foundation Stress.Fixed Stress.Fixed.Construction
open Selection.Observation.Estimate
open Discrete (Raw moment)
open Thermal.Dose.Transport (magnet magnet_pos)
open Trace (Motion)
open Trace.Motion (special)
open Ward.Detector (point)

variable {ν : Mesh.Grid.Law} {m n R : ℕ} {U : Raw} {a : Spacing} {E X : ℝ}

def marked (ν : Mesh.Grid.Law) (q : Motion) (a : Spacing) (l : Fin n → Fin 2)
    (x : Fin n → Site) : ℝ :=
  ∑ k, q.weight (point a (x k)) * spinMoment ν l x

private theorem combine {Y L Q b : ℝ} {p : Point 2}
    (hY : 0 ≤ Y) (hX : 0 ≤ X) (hp : ‖p‖ ≤ X)
    (hl : |L - b| ≤ 9 * 300^3 * 4 * Y) (hr : |Q| ≤ 9 * 300^3 * (64*X+80) * Y) :
    |special.weight p * L + Q - special.weight p * b| ≤
      9 * 300^3 * (84 + 72*X) * Y := by
  have hw : |special.weight p| ≤ 2 * X := by
    rw [Trace.Motion.weight,abs_mul,abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left
      ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ _).trans hp)) zero_le_two
  rw [add_sub_right_comm,← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  refine (add_le_add (mul_le_mul hw hl (abs_nonneg _) (by positivity)) hr).trans ?_
  linarith only [hY]

theorem contact (hν : IsFreeBoundaryState betaChi ν) :
    ∃ B D κ : ℝ, 1 ≤ B ∧ 1 ≤ D ∧ 0 < κ ∧
    ∀ {m : ℕ} {U : Raw} {E : ℝ} (a : Spacing), 1 ≤ m → a.val * (64*m:ℕ) ≤ 1 →
      0 ≤ E → CubicTensor U → (∀ i j, IsScalarProbe (fun ω => U ω i j)) →
      (∀ i j, DependsOn (fun ω => U ω i j) (box m : Set Site)) →
      (∀ i j, prediction (fun ω => U ω i j) m ≤ E / (m:ℝ)^3) →
      ∃ c : ℝ, ∀ {R n : ℕ} (l : Fin n → Fin 2) (x : Fin n → Site) (q : Motion)
        {X : ℝ}, 0 ≤ X → (∀ k, ‖point a (x k)‖ ≤ X) → B * m ≤ R → Apart x R →
        |interior ν q a U l x (64*m) - c * marked ν q a l x| ≤
          n * (9 * 300^3 * (84 + 72*X) *
            (B * E * ((4096*(m:ℝ))/R)^κ * (D * magnet ν R)^n)) := by
  obtain ⟨B,D,κ,hB,hD,hκ,h⟩ := project hν
  refine ⟨B,D,κ,hB,hD,hκ,?_⟩
  intro m U E a hm hr hE hU hs hd hp
  obtain ⟨c,hc⟩ := h a hm hE hs hd hp
  refine ⟨c (linear a),?_⟩
  intro R n l x q X hX ht hR hx
  let Y := B * E * ((4096*(m:ℝ))/R)^κ * (D * magnet ν R)^n
  have h₀ : 0 < (R:ℝ) :=
    lt_of_lt_of_le (mul_pos (zero_lt_one.trans_le hB) (Nat.cast_pos.mpr hm)) hR
  have hmag := magnet_pos hν (Nat.cast_pos.mp h₀)
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hm' : 0 < 64*m := by omega
  rw [interior,marked,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (show (∑ _ : Fin n, 9 * (300:ℝ)^3 * (84+72*X) * Y) = _ by simp [Y]).le)
  refine Finset.sum_le_sum fun k _ => ?_
  have hl := hc l x k hR hx (linear a) 4 (by norm_num)
    (fun z hz => kernel_linear hm' hz a)
  cases q with
  | dilation =>
    simp only [localField,Trace.Motion.weight,one_mul]
    exact hl.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith only [hX] : (4:ℝ) ≤ 84+72*X) (by positivity)) hY)
  | special =>
    let p := point a (x k)
    have hf : |shell ν a U l x (64*m) (x k) (remainder a p)| ≤
        9 * 300^3 * (64*X+80) * Y := by
      refine cancel hν hU (b := c (remainder a p)) l x hx k (fun y hy =>
        hc l y k hR hy (remainder a p) _ (by positivity) ?_)
      intro z hz i j
      refine (kernel_remainder hm' hz a p i j).trans ?_
      linarith only [show ‖p‖ ≤ X from ht k, hr]
    rw [localField,shell_split,mul_left_comm (c (linear a))]
    exact combine hY hX (ht k) hl hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Hole
end
