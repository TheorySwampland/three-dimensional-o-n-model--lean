module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Slope
import Mathlib.Tactic.Linarith

/-! The central mark separates two words at positive distinct times. Small opposite displacements of the stress leave the other marks strictly on their respective sides. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory NonGaussian Set
open Critical.Rotation (Plane)
open NonGaussian.Harmonic.Spectrum (place place_time)
open Axis.Probe (Letter)
open Axis.Purity.Insert (Grid Column)
open Planar.Stress.WardFlux (entry)
open Planar.Stress.WardFlux.Single (Fields)
open Selection.Network.Eliminate.Origin.Cap
open QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b e q : ℝ}
    {L : Fin m → Letter} {B : Fin n → Letter} {c : Letter}

def gap (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) : Fin (m+n) → ℝ :=
  Fin.append (fun i => -(a+x i)) (fun j => b+y j)

def lift (x : Fin m → ℝ) (a : ℝ) : Fin m → ℝ := fun i => a+x i

def surround (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) : Fin (m+(n+1)) → ℝ :=
  Fin.append (fun i => -(a+x i)) (Fin.cons 0 (lift y b))

def center (m n : ℕ) : Fin (m+(n+1)) := Fin.natAdd m 0

def join (L : Fin m → Letter) (B : Fin n → Letter) (c : Letter) : Fin (m+(n+1)) → Letter :=
  Fin.append L (Fin.cons c B)

theorem join_center (L : Fin m → Letter) (B : Fin n → Letter) (c : Letter) :
    join L B c (center m n) = c := by simp [join,center]

theorem surround_center (x : Fin m → ℝ) (y : Fin n → ℝ) (a b : ℝ) :
    surround x y a b (center m n) = 0 := by simp [surround,center]

def Separated (x : Fin m → ℝ) := (∀ i, 0 < x i) ∧ Function.Injective x

variable (hx : Separated x) (hy : Separated y)

include hx

theorem Separated.nonneg (i) : 0 ≤ x i := (hx.1 i).le

theorem Separated.lifted (ha : 0 < a) : Separated (lift x a) :=
  ⟨fun i => add_pos ha (hx.1 i),fun _ _ he => hx.2 (add_left_cancel he)⟩

theorem Separated.cons_nonneg (i : Fin (m+1)) : 0 ≤ (Fin.cons 0 x : Fin (m+1) → ℝ) i := by
  cases i using Fin.cases with
  | zero => exact le_rfl
  | succ i => exact hx.nonneg i

theorem Separated.cons_injective : Function.Injective (Fin.cons 0 x : Fin (m+1) → ℝ) :=
  Fin.cons_injective_iff.mpr ⟨fun ⟨i,hi⟩ => (hx.1 i).ne' hi,hx.2⟩

theorem Separated.snoc_nonneg (i : Fin (m+1)) : 0 ≤ (Fin.snoc x 0 : Fin (m+1) → ℝ) i := by
  cases i using Fin.lastCases with
  | last => rw [Fin.snoc_last]
  | cast j => rw [Fin.snoc_castSucc]; exact hx.nonneg j

theorem Separated.snoc_injective : Function.Injective (Fin.snoc x 0 : Fin (m+1) → ℝ) :=
  Fin.snoc_injective_iff.mpr ⟨hx.2,fun ⟨i,hi⟩ => (hx.1 i).ne' hi⟩

include hy

theorem surround_injective (ha : 0 < a) (hb : 0 < b) :
    Function.Injective (surround x y a b) := by
  refine Fin.append_injective_iff.mpr ⟨fun _ _ he => hx.2 (add_left_cancel (neg_injective he)),
    (hy.lifted hb).cons_injective,fun i j => ne_of_lt ?_⟩
  exact lt_of_lt_of_le (neg_neg_of_pos (add_pos ha (hx.1 i))) ((hy.lifted hb).cons_nonneg j)

omit hx hy in
theorem surround_continuous (x : Fin m → ℝ) (y : Fin n → ℝ)
    {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun t => surround x y (a t) (b t)) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.addCases with
  | left i =>
    simp only [surround,Fin.append_left]
    exact (ha.add continuous_const).neg
  | right j =>
    cases j using Fin.cases with
    | zero =>
      simp only [surround,Fin.append_right,Fin.cons_zero]
      exact continuous_const
    | succ j =>
      simp only [surround,Fin.append_right,Fin.cons_succ,lift]
      exact hb.add continuous_const

theorem path_left (ha : 0 < a) (hb : 0 < b) :
    Path (surround x y a b) (center m n) (-1) (fun e => surround x y (a+2*e) b) where
  continuous := surround_continuous x y (continuous_const.add (continuous_const.mul continuous_id))
    continuous_const
  origin := by simp
  center _ _ := surround_center ..
  injective _ he := surround_injective hx hy (by linarith) hb
  away e he j := by
    cases j using Fin.addCases with
    | left i =>
      simp only [surround,Fin.append_left]
      linarith [hx.1 i]
    | right j =>
      rw [surround,Fin.append_right]
      exact ne_of_gt ((show -1*e < 0 by linarith).trans_le ((hy.lifted hb).cons_nonneg _))

theorem path_right (ha : 0 < a) (hb : 0 < b) :
    Path (surround x y a b) (center m n) 1 (fun e => surround x y a (b+2*e)) where
  continuous := surround_continuous x y continuous_const
    (continuous_const.add (continuous_const.mul continuous_id))
  origin := by simp
  center _ _ := surround_center ..
  injective _ he := surround_injective hx hy ha (by linarith)
  away e he j := by
    cases j using Fin.addCases with
    | left i =>
      simp only [surround,Fin.append_left]
      linarith [hx.1 i]
    | right j =>
      cases j using Fin.cases with
      | zero =>
        simp only [surround,Fin.append_right,Fin.cons_zero]
        linarith
      | succ j =>
        simp only [surround,Fin.append_right,Fin.cons_succ,lift]
        linarith [hy.1 j]


omit hx hy in
theorem vary_surround (x : Fin m → ℝ) (y : Fin n → ℝ) (a b e : ℝ) :
    vary (surround x y a b) (center m n) e =
      fun j => surround x y (a+e) (b-e) j + e := by
  funext j
  cases j using Fin.addCases with
  | left j =>
    have h : Fin.castAdd (n+1) j ≠ center m n := by
      intro h
      have ht := congrArg Fin.val h
      change j.val = m+0 at ht
      omega
    simp only [vary,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero,
      add_zero,surround,Fin.append_left]
    linarith
  | right j =>
    cases j using Fin.cases with
    | zero => simp [vary,center,surround]
    | succ j =>
      have h : Fin.natAdd m j.succ ≠ center m n := by
        intro h
        have ht := congrArg Fin.val h
        change m+(j.val+1) = m+0 at ht
        omega
      simp only [vary,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne h,smul_zero,
        add_zero,surround,Fin.append_right,Fin.cons_succ,lift]
      linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
