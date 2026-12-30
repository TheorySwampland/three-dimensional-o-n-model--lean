module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Redraw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! One public stopping index per candidate, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open Finset StatisticalMechanics Scale
open Trial.Magnetic (Entry old fresh)
open Budget.Geometry (location kept cell border)

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N)
    {U : Finset Site}

def wall (o : Site) : ℕ → Finset Site
  | 0 => move o (box t.r)
  | i+1 => Geometry.border (t.mesh i) 1 (Geometry.cell (t.mesh i) o)

def exactAt (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) : Finset Trial.Magnetic.Entry :=
  Trial.Magnetic.old (truth (t.wall (Geometry.location t.r ω b) i))

def trialAt (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) : Finset Trial.Magnetic.Entry :=
  Trial.Magnetic.fresh {t.tag U ω b i}

def response (ω : t.Ω U) (b : ↥(t.B U)) (i : ℕ) (j : t.StopIndex) :=
  if j.val < i then t.trialAt ω b j.val else t.exactAt ω b i

def selected (ω : t.Ω U) := Geometry.kept t.r (t.V U) ω

/-- S is the set already processed at level i. -/
def stage (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (z : t.Stops U) :=
  (t.selected ω).biUnion fun b => t.response ω b (if b ∈ S then i+1 else i) (z b)

def other (ω : t.Ω U) (i : ℕ) (S : Finset ↥(t.B U)) (z : t.Stops U) (b : ↥(t.B U)) :=
  ((t.selected ω).erase b).biUnion fun c => t.response ω c (if c ∈ S then i+1 else i) (z c)

variable {i : ℕ} (ω : t.Ω U) {S : Finset ↥(t.B U)} {b : ↥(t.B U)}

theorem before (hb : b ∈ t.selected ω) (hu : b ∉ S) (i : ℕ) (z : t.Stops U)
    (j : t.StopIndex) :
    t.stage ω i S (Function.update z b j) = t.other ω i S z b ∪ t.response ω b i j := by
  unfold stage other
  rw [← insert_erase hb,biUnion_insert,Function.update_self,ite_eq_right hu,
    erase_insert (notMem_erase _ _),union_comm]
  congr 1
  exact biUnion_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]

theorem after (hb : b ∈ t.selected ω) (S : Finset ↥(t.B U)) (i : ℕ) (z : t.Stops U)
    (j : t.StopIndex) :
    t.stage ω i (insert b S) (Function.update z b j) =
      t.other ω i S z b ∪ t.response ω b (i+1) j := by
  unfold stage other
  rw [← insert_erase hb,biUnion_insert,Function.update_self,ite_eq_left (mem_insert_self _ _),
    erase_insert (notMem_erase _ _),union_comm]
  congr 1
  refine biUnion_congr rfl fun x hx => ?_
  have h := ne_of_mem_erase hx
  simp only [Function.update_of_ne h,mem_insert,h,false_or]

theorem stage_zero (z : t.Stops U) :
    t.stage ω 0 ∅ z = Trial.Magnetic.old (truth (t.A U ω)) := by
  simp only [stage,notMem_empty,ite_false,response,Nat.not_lt_zero,exactAt,wall,selected,
    A,Geometry.observed,Trial.Magnetic.old,truth,biUnion_image]

theorem advance (i : ℕ) (z : t.Stops U) :
    t.stage ω i (t.selected ω) z = t.stage ω (i+1) ∅ z := by
  exact biUnion_congr rfl fun b hb => by simp only [hb,ite_true,notMem_empty,ite_false]

theorem other_update (b : ↥(t.B U)) (S : Finset ↥(t.B U)) (i : ℕ)
    (z : t.Stops U) (j : t.StopIndex) :
    t.other ω i S (Function.update z b j) b = t.other ω i S z b :=
  biUnion_congr rfl fun x hx => by rw [Function.update_of_ne (ne_of_mem_erase hx)]

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {U : Finset Site}

private def swapIndex (b : ↥(t.B U)) : Equiv.Perm (t.Stops U × t.StopIndex) where
  toFun p := (Function.update p.1 b p.2,p.1 b)
  invFun p := (Function.update p.1 b p.2,p.1 b)
  left_inv := by rintro ⟨z,j⟩; simp
  right_inv := by rintro ⟨z,j⟩; simp

private theorem point (z : t.Stops U) :
    (t.exits U).real {z} = ∏ b, t.firstExit.toMeasure.real {z b} := by
  simp only [Measure.real,exits,Measure.pi_singleton,ENNReal.toReal_prod]

private theorem swap_cost (b : ↥(t.B U)) (z : t.Stops U) (j : t.StopIndex) :
    (t.exits U).real {Function.update z b j} * t.firstExit.toMeasure.real {z b} =
      (t.exits U).real {z} * t.firstExit.toMeasure.real {j} := by
  rw [t.point,t.point,← mul_prod_erase _ _ (mem_univ b),← mul_prod_erase _ (fun i =>
    t.firstExit.toMeasure.real {z i}) (mem_univ b),Function.update_self]
  have he : (∏ i ∈ univ.erase b, t.firstExit.toMeasure.real {Function.update z b j i}) =
      ∏ i ∈ univ.erase b, t.firstExit.toMeasure.real {z i} := by
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [he]
  ring

theorem redraw_exit (b : ↥(t.B U)) (F : t.Stops U → ℝ) :
    (∫ z, ∫ j, F (Function.update z b j) ∂t.firstExit.toMeasure ∂t.exits U) =
      ∫ z, F z ∂t.exits U := by
  let H (p : t.Stops U × t.StopIndex) :=
    (t.exits U).real {p.1} * (t.firstExit.toMeasure.real {p.2} * F p.1)
  have h := Equiv.sum_comp (t.swapIndex b) H
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := H)] at h
  have he (z : t.Stops U) (j : t.StopIndex) :
      H (t.swapIndex b (z,j)) = (t.exits U).real {z} *
        (t.firstExit.toMeasure.real {j} * F (Function.update z b j)) := by
    change (t.exits U).real {Function.update z b j} *
      (t.firstExit.toMeasure.real {z b} * F (Function.update z b j)) = _
    rw [← mul_assoc,t.swap_cost,mul_assoc]
  simp_rw [he,← mul_sum] at h
  have hc (z : t.Stops U) : (∑ j, H (z,j)) = (t.exits U).real {z} * F z := by
    have h0 : (∫ _ : t.StopIndex, F z ∂t.firstExit.toMeasure) = F z := by simp
    rw [integral_fintype .of_finite] at h0
    simp only [smul_eq_mul] at h0
    simp only [H,← mul_sum,h0]
  simp_rw [hc] at h
  simp only [integral_fintype .of_finite,smul_eq_mul]
  exact h

end

section

variable {β : ℝ}

open Finset MeasureTheory Scale

variable {ν : State} {R : ℕ} {N : ℝ} (t : Grid β ν R N) {i : ℕ}

private theorem first_indicator (S : Set t.StopIndex) (x : ℝ) :
    (∫ j, S.indicator (fun _ => x) j ∂t.firstExit.toMeasure) =
      t.firstExit.toMeasure.real S * x := by
  rw [integral_indicator (Set.to_countable S).measurableSet,setIntegral_const,smul_eq_mul]

theorem split (hi : i < t.f) (F G : t.StopIndex → ℝ) {u v w e : ℝ}
    (h₀ : ∀ j : t.StopIndex, j.val < i → F j = G j)
    (h₁ : ∀ j : t.StopIndex, i ≤ j.val → F j = u)
    (h₂ : ∀ j : t.StopIndex, j.val = i → G j = v)
    (h₃ : ∀ j : t.StopIndex, i < j.val → G j = w)
    (h : u ≤ (1-t.continuation i)*v + t.continuation i*w + e) :
    (∫ j, F j ∂t.firstExit.toMeasure) ≤
      (∫ j, G j ∂t.firstExit.toMeasure) + t.survival i * e := by
  let j₀ : t.StopIndex := ⟨i,by omega⟩
  let A : Set t.StopIndex := {j | i ≤ j.val}
  let B : Set t.StopIndex := {j₀}
  let C : Set t.StopIndex := {j | i+1 ≤ j.val}
  have he : (fun j => F j - G j) = fun j =>
      A.indicator (fun _ => u) j - B.indicator (fun _ => v) j -
      C.indicator (fun _ => w) j := by
    funext j
    simp only [A,B,C,Set.indicator,Set.mem_ofPred_eq,Set.mem_singleton_iff,Fin.ext_iff,j₀]
    rcases lt_trichotomy j.val i with hj|hj|hj
    · simp [h₀ j hj,hj.not_ge,hj.ne,show ¬i+1 ≤ j.val by omega]
    · simp [h₁ j hj.ge,h₂ j hj,hj]
    · simp [h₁ j hj.le,h₃ j hj,hj.ne',show i+1 ≤ j.val by omega,hj.le]
  rw [← sub_le_iff_le_add',← integral_sub .of_finite .of_finite,he,
    integral_sub .of_finite .of_finite,integral_sub .of_finite .of_finite,
    t.first_indicator,t.first_indicator,t.first_indicator]
  unfold A B C
  rw [t.firstExit_tail hi.le,t.firstExit_point,t.firstExit_tail hi,t.survival_next]
  change t.survival i * u - t.stopWeight i * v - _ ≤ _
  rw [t.stopWeight_eq hi]
  linarith only [mul_le_mul_of_nonneg_left h (t.survival_pos i).le]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
end
