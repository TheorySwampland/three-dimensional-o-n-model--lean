module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Optical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For a bounded length perturbation only the magnetic point changes. Each such change gains one factor of the source amplitude before the two endpoints are paired. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

theorem leg_delta (G : Frame) (a l : ℝ) (z : Site) (f ω : Point 2 → ℝ) :
    leg G a l z f 0 - leg G a l z f ω =
      (Reference.increment G a (ω (G.position z)) * f (G.position z)) • G.point (G.position z) := by
  rw [leg,leg,← smul_sub,Frame.insert,Frame.insert,sub_sub_sub_cancel_left,← sub_smul,smul_smul,
    ← Reference.coefficient_delta _ _ l,Frame.correction_eq,Frame.correction_eq,Pi.zero_apply]
  congr 1
  ring

theorem unit_change {G : Frame} {a l : ℝ} {P : Pricing ν ceiling}
    (h : Cloud.Prepared P G b) (hb : b ∈ Ioc (0:ℝ) 1)
    (hf : PositiveSource f ceiling) (ht : f (G.position j) ≤ T*ceiling)
    (hc : |Reference.increment G a (ω (G.position j))| ≤ D) :
    Paid (G.region j b) (G.site f) (leg G a l j f 0 - leg G a l j f ω)
      (T * (D*ceiling*P.magnetic)/b^4) := by
  rw [leg_delta]
  refine (((h.point hf j).1).smul _).mono ?_
  rw [abs_mul,abs_of_nonneg (hf.range _).1]
  have hD := (abs_nonneg _).trans hc
  have hT := (hf.range _).1.trans ht
  have hm := P.magnetic_pos
  refine le_trans (mul_le_mul (mul_le_mul hc ht (hf.range _).1 hD)
    (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge hb.1 hb.2
      (by norm_num : -(4:ℝ) ≤ -(3/4:ℝ))) hm.le)
    (mul_nonneg hm.le (rpow_nonneg hb.1.le _)) (mul_nonneg hD hT)) ?_
  rw [rpow_neg hb.1.le,rpow_ofNat]
  exact le_of_eq (by ring)

theorem cost {G : Frame} {a l : ℝ} {P : Pricing ν ceiling}
    (h : Cloud.Prepared P G b) (hb : b ∈ Ioc (0:ℝ) 1) (hT : T ∈ Icc (0:ℝ) 1)
    (hf : Account G a l j f 0 M σ b v)
    (ht : ∀ z, f (G.position z) ≤ T*ceiling)
    (hc : ∀ z ∈ ({0,j} : Finset Site), |Reference.increment G a (ω (G.position z))| ≤ D)
    (hp : G.Pairing f j b b K) (hk : 0 < K) :
    let E := D*ceiling*P.magnetic
    |Reading G a l j f 0 - Reading G a l j f ω| ≤
      (K*E*M + K*(E+M)*E) * T/b^8 := by
  intro E
  have he := Cloud.cov_error hp hf.left.full hf.right.full
    (unit_change h hb hf.source (ht 0) (hc 0 (by simp)))
    (unit_change h hb hf.source (ht j) (hc j (by simp)))
  rw [Real.dist_eq] at he
  have h₀ := hb.1
  have hd := (abs_nonneg _).trans (hc 0 (by simp))
  have h₁ : T*E/b^4 ≤ E/b^4 := by
    have hc' := P.magnetic_pos
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (mul_nonneg (mul_nonneg hd (exp_pos _).le) hc'.le) hT.2) (by positivity)
  refine he.trans ?_
  have h₂ := (unit_change (l := l) h hb hf.source (ht j) (hc j (by simp))).nonneg
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add h₁ le_rfl) hk.le) h₂))
      (le_of_eq ?_)
  unfold E
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
