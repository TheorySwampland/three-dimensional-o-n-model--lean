module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Chess.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Power.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Stack
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Chess
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-! Two independent thermal boards give both trace moments for a single mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Chess

open Matrix
open Equator.Loop.Time.Light
open Slab.Chess (Model SpinRow Box Mark origin square period)
open Planar.Recovery.Plane.Defect.Chess (splitFields)
open Strip.Chess (spatial)
open Strip.Board.Space (flat flat_data)
open scoped Kronecker Matrix.Norms.L2Operator

variable (β : Length.Band)

def double (n : ℕ) (S : ℕ+) : Model (SpinRow n S × SpinRow n S) where
  atom x := (spatial β n S).atom x.1 * (spatial β n S).atom x.2
  bond := (spatial β n S).bond ⊗ₖ (spatial β n S).bond
  atom_nonneg x := mul_nonneg ((spatial β n S).atom_nonneg x.1) ((spatial β n S).atom_nonneg x.2)
  bond_nonneg x y :=
    mul_nonneg ((spatial β n S).bond_nonneg x.1 y.1) ((spatial β n S).bond_nonneg x.2 y.2)
  gram := (spatial β n S).gram.kronecker (spatial β n S).gram

theorem double_path (n : ℕ) (S : ℕ+) {b d : ℕ} [NeZero b] [NeZero d]
    (x : Slab.Chess.Field (SpinRow n S × SpinRow n S) b d) :
    (double β n S).path x =
      (spatial β n S).path (fun i j => (x i j).1) * (spatial β n S).path (fun i j => (x i j).2) := by
  simp only [Model.path,double,Matrix.kroneckerMap_apply,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by ring

theorem double_sum_path (n : ℕ) (S b d : ℕ+) :
    (∑ x : Slab.Chess.Field (SpinRow n S × SpinRow n S) b.val d.val, (double β n S).path x) =
      (Strip.Flat.Z β n S b d)^2 := by
  let _ : Fintype (Slab.Chess.Field (SpinRow n S) b.val d.val) := inferInstance
  calc
    _ = ∑ x : Slab.Chess.Field (SpinRow n S) b.val d.val × Slab.Chess.Field (SpinRow n S) b.val d.val,
        (spatial β n S).path x.1 * (spatial β n S).path x.2 :=
      Fintype.sum_equiv (splitFields (SpinRow n S) b.val d.val) _ _ fun x => double_path β n S x
    _ = _ := by rw [Fintype.sum_prod_type,← Finset.sum_mul_sum,Strip.Chess.sum_path,pow_two]

theorem double_total_one (n : ℕ) (S : ℕ+) (k l m m' : ℕ) [NeZero m] [NeZero m'] :
    (double β n S).total (1 : Mark (SpinRow n S × SpinRow n S) k l m m') =
      (↑((((flat β n (period m k) (period m' l)) ^ S.val).trace)^2) : ℂ) := by
  rw [Model.total_one,← Complex.ofReal_sum]
  have h := double_sum_path β n S (period m k) (period m' l)
  rw [← (flat_data β n (period m k) (period m' l)).2.2 S] at h
  exact congrArg Complex.ofReal h

theorem moment (n j k : ℕ) (S : ℕ+) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (f : Box (SpinRow n S × SpinRow n S) k k → ℂ)
    (hmark : (double β n S).total (origin (2*2^j) (2*2^j) f) = (x : ℂ))
    (hsmall : (double β n S).total (square f) = (y : ℂ)) :
    let m := 2*2^j
    let N := period m k
    x^(4*m^2) ≤ ((flat β n N N)^S.val).trace^(8*(m^2-1)) * y^(m^2) := by
  let r := (2 : ℕ)^j
  let m := 2*r
  let N := period m k
  let z := ((flat β n N N)^S.val).trace
  have h := (double β n S).mark_bound j f
  change ‖(double β n S).total (origin m m f)‖^(m*m) ≤
    ‖(double β n S).total (square f)‖^(r*r) *
      ‖(double β n S).total (1 : Mark (SpinRow n S × SpinRow n S) k k m m)‖^(m*m-1) at h
  rw [hmark,hsmall,double_total_one β n S k k m m] at h
  change ‖(x : ℂ)‖^(m*m) ≤ ‖(y : ℂ)‖^(r*r) * ‖((z^2 : ℝ) : ℂ)‖^(m*m-1) at h
  rw [Complex.norm_of_nonneg hx,Complex.norm_of_nonneg hy,Complex.norm_of_nonneg (sq_nonneg z)] at h
  have h' := pow_le_pow_left₀ (pow_nonneg hx _) h 4
  simp only [mul_pow,← pow_mul] at h'
  have hxpow : m*m*4 = 4*m^2 := by ring
  have hypow : r*r*4 = m^2 := by dsimp only [m]; ring
  have hzpow : 2*(m*m-1)*4 = 8*(m^2-1) := by rw [pow_two]; ring
  rw [hxpow,hypow,hzpow] at h'
  exact h'.trans_eq (mul_comm _ _)

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- The same mark realizes a positive-time moment on the large and small torus. -/
def Marks (n j k : ℕ) (t : ℕ+) (B : Matrix I I ℝ) (C : Matrix J J ℝ) : Prop :=
  ∀ a : ℕ+, ∃ f : Box (SpinRow n (a*t) × SpinRow n (a*t)) k k → ℂ,
    (double β n (a*t)).total (origin (2*2^j) (2*2^j) f) = (↑((B^a.val).trace) : ℂ) ∧
    (double β n (a*t)).total (square f) = (↑((C^a.val).trace) : ℂ)

theorem trace_bound {n j k : ℕ} {t : ℕ+} {B : Matrix I I ℝ} {C : Matrix J J ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hmarks : Marks β n j k t B C) :
    let m := 2*2^j
    let N := period m k
    let K := flat β n N N
    ∀ a : ℕ, 0 < a →
      (B^a).trace^(4*m^2) ≤ (K^(a*t.val)).trace^(8*(m^2-1)) * (C^a).trace^(m^2) := by
  dsimp only
  intro a ha
  let a' : ℕ+ := ⟨a,ha⟩
  obtain ⟨f,hmark,hsmall⟩ := hmarks a'
  exact moment β n j k (a'*t) (hB.pow a).trace_nonneg (hC.pow a).trace_nonneg f hmark hsmall

theorem normalized_bound {n j k : ℕ} {t : ℕ+} {B : Matrix I I ℝ} {C : Matrix J J ℝ}
    (hB : B.PosSemidef) (hC : C.PosSemidef) (hmarks : Marks β n j k t B C) {p : ℝ}
    (hpressure : let m := 2*2^j; let N := period m k; Real.exp (p * (m : ℝ)^2) ≤ ‖flat β n N N‖) :
    let m := 2*2^j
    let N := period m k
    (‖B‖ / ‖flat β n N N‖^(2*t.val))^4 ≤ C.trace / Real.exp (8*(t.val : ℝ)*p) := by
  let m := 2*2^j
  let N := period m k
  have hm : 1 ≤ m := Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos (by decide) _))
  exact Planar.Recovery.Plane.Defect.normalized_bound (flat β n N N) B C (flat_data β n N N).1 hB hC t.val m hm
    (trace_bound β hB hC hmarks) hpressure

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Chess
end
