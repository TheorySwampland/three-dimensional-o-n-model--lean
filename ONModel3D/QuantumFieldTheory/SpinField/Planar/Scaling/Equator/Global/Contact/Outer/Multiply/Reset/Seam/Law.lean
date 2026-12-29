module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Insertion.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Column
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Channel.Transfer.Gram

/-! The two finite Clamp.conditional references keep either the original rim
or the original rim together with the seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam

open Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {X S Z R I : Type} [Fintype X] [Fintype S] [Fintype Z] [Fintype R]
    [DecidableEq S] [DecidableEq Z] [DecidableEq I]

abbrev Table (X S Z R : Type) := Matrix ((X × S) × Z) R ℝ

def augment (p : Table X S Z R) : Matrix (X × (S × Z)) R ℝ :=
  .of fun w r => p ((w.1,w.2.1),w.2.2) r

def liftLabel (a : (X × S) × Z → I) (w : X × (S × Z)) := a ((w.1,w.2.1),w.2.2)

def labelSmall (p : Table X S Z R) (a : (X × S) × Z → I) (s : S) (z : Z) (i : I) :=
  labelMass (Clamp.row (augment p)) (liftLabel a) (s,z) i

def labelLarge (p : Table X S Z R) (a : (X × S) × Z → I) (z : Z) (i : I) :=
  labelMass (Clamp.row p) a z i

def delta (p : Table X S Z R) (a : (X × S) × Z → I) (s : S) (z : Z) (i : I) :=
  labelSmall p a s z i - labelLarge p a z i

def exteriorGiven (p : Table X S Z R) (a : (X × S) × Z → I) (i : I) (z : Z) (r : R) : ℝ :=
  Redraw.mass (Label.tag a) (p.col r) (i,z) / Redraw.mass (Label.tag a) (Clamp.row p) (i,z)

def redrawAmplitude (p : Table X S Z R) (a : (X × S) × Z → I) (w : (X × S) × Z) (r : R) : ℝ :=
  Real.sqrt (Clamp.row p w) * Real.sqrt (exteriorGiven p a (a w) w.2 r)

def tvError (p : Table X S Z R) (a : (X × S) × Z → I) : ℝ :=
  ∑ r, ∑ w, |p w r - Redraw.redrawLeft (Label.tag a) (Clamp.row p) (fun t => p t.1 t.2) (w,r)|

def forecastError [Fintype I] (p : Table X S Z R) (a : (X × S) × Z → I) : ℝ :=
  ∑ w, Clamp.row p w * ∑ i, (delta p a w.1.2 w.2 i)^2

def project {L K E : Type} [Fintype L] [Fintype E] [DecidableEq K]
    (p : Matrix (L × K) E ℝ) : Matrix (L × K) (L × K) ℂ :=
  controlled fun z => realOuter fun x => Real.sqrt (Clamp.conditional p z x)

def large (p : Table X S Z R) : Matrix ((X × S) × Z) ((X × S) × Z) ℂ := project p

def small (p : Table X S Z R) : Matrix ((X × S) × Z) ((X × S) × Z) ℂ :=
  Matrix.reindex (Equiv.prodAssoc X S Z).symm (Equiv.prodAssoc X S Z).symm (project (augment p))

variable {p : Table X S Z R}

omit [DecidableEq S] in
theorem exteriorGiven_nonneg (hp : ∀ w r, 0 ≤ p w r) (a : (X × S) × Z → I) (i : I) (z : Z) (r : R) :
    0 ≤ exteriorGiven p a i z r := div_nonneg (Redraw.mass_nonneg _ (fun w => hp w r) _)
      (Redraw.mass_nonneg _ (fun w => sum_nonneg fun r _ => hp w r) _)

omit [DecidableEq S] in
theorem exteriorGiven_total (p : Table X S Z R) (a : (X × S) × Z → I) (i : I) (z : Z) :
    ∑ r, exteriorGiven p a i z r ≤ 1 := by
  let m := Redraw.mass (Label.tag a) (Clamp.row p) (i,z)
  have h : (∑ r, Redraw.mass (Label.tag a) (p.col r) (i,z)) = m := by
    simp only [m,Redraw.mass,Matrix.col_apply,Clamp.row]
    exact sum_comm
  simp only [exteriorGiven,← sum_div,h]
  by_cases hm : m = 0
  · simp [hm]
  · exact (div_self hm).le

omit [DecidableEq S] in
theorem redrawAmplitude_error (hp : ∀ w r, 0 ≤ p w r) (a : (X × S) × Z → I) :
    (∑ r, ∑ w, (Real.sqrt (p w r) - redrawAmplitude p a w r)^2) ≤ tvError p a := by
  refine sum_le_sum fun r _ => sum_le_sum fun w _ => ?_
  have hrow : 0 ≤ Clamp.row p w := sum_nonneg fun r _ => hp w r
  have hR : Redraw.redrawLeft (Label.tag a) (Clamp.row p) (fun t => p t.1 t.2) (w,r) =
      Clamp.row p w * exteriorGiven p a (a w) w.2 r := by
    let m := Redraw.mass (Label.tag a) (Clamp.row p) (a w,w.2)
    let c := Redraw.mass (Label.tag a) (p.col r) (a w,w.2)
    change Clamp.row p w / m * c = Clamp.row p w * (c / m)
    ring
  rw [hR,redrawAmplitude,← Real.sqrt_mul hrow]
  exact Channel.sqrt_sub_sq (hp _ _) (mul_nonneg hrow (exteriorGiven_nonneg hp a _ _ _))

open scoped Matrix.Norms.L2Operator in
private theorem norm_project_le_one {L K E : Type} [Fintype L] [Fintype K] [Fintype E]
    [DecidableEq L] [DecidableEq K] {p : Matrix (L × K) E ℝ} (hp : ∀ w e, 0 ≤ p w e) :
    ‖project p‖ ≤ 1 := by
  refine controlled_norm_le (fun u => realOuter fun x => Real.sqrt (Clamp.conditional p u x)) zero_le_one fun u => norm_realOuter_le_one ?_
  rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one,amplitudeVector_norm_sq,one_pow]
  simpa only [Real.sq_sqrt (Clamp.conditional_nonneg hp _ _)] using Clamp.conditional_total p u

theorem norm_large_le_one [DecidableEq X] (hp : ∀ w r, 0 ≤ p w r) : ‖large p‖ ≤ 1 :=
  norm_project_le_one hp

theorem norm_small_le_one [DecidableEq X] (hp : ∀ w r, 0 ≤ p w r) : ‖small p‖ ≤ 1 := by
  rw [small,norm_reindex]
  exact norm_project_le_one fun w r => hp ((w.1,w.2.1),w.2.2) r

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset.Seam
end
