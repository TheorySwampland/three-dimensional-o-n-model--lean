module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Column.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Variation.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Source
import Mathlib.Tactic.Abel

/-! Evaluate the finite interpolation integral on each potential layer. The displaced identity keeps the directional remainder until passage to the translation quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line

open Finset
open Actual.Update.Power (Form extract weight weight_power)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold
open scoped Classical

variable {E : Type} [AddCommGroup E] [Module ℝ E] {d n k : ℕ}

open Reference
open Update (Layers)
open Actual.Update.Power (source_form vary_form center)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K : Channel (width m) A}
    {q z : Letters A} (hc : Meet.Mixing.Interior K) (hq : ∀ L x, 0 < entries q L x)
open Potential (increment)
open Update.Field (source raw)
open Potential.Variation (gap)
open Overlap (stage)

def value (A : Type) (r : ℕ) (x : Recovery.Letter.Word A r) : Layers A →ₗ[ℝ] ℝ where
  toFun H := H r x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem layer {P : E → Layers A} (h : Form k P) (hk : k ≤ d+1) (u v : E) :
    ∑ i ∈ range (d+1), node d i •
      extract k 1 (fun x => P (u + (i:ℝ) • v + x • v)) =
      P (u+v) - P u := by
  funext r x
  have ht := quadrature (h.map (value A r x)) hk u v
  simpa only [extract,value,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,Pi.sub_apply] using ht

def weighted (d : ℕ) (F : ℕ → Layers A) := ∑ i ∈ range (d+1), node d i • F i

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem weighted_const (d : ℕ) (F : Layers A) : weighted d (fun _ => F) = F := by
  rw [weighted,← sum_smul,total,one_smul]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem weighted_sum (d n : ℕ) (F : ℕ → ℕ → Layers A) :
    weighted d (fun i => ∑ j ∈ range n, F i j) =
      ∑ j ∈ range n, weighted d (fun i => F i j) := by
  simp only [weighted,smul_sum]
  rw [sum_comm]

def integral (d : ℕ) (H V : Layers A) : Layers A :=
  weighted d (fun i => Column.finite hc hq (d+1) (H + (i:ℝ) • V) V)

theorem integral_split (d : ℕ) (H V : Layers A) :
    integral hc hq d H V = ∑ j ∈ range (d+1),
      weighted d (fun i => Potential.increment hc hq j (H + (i:ℝ) • V) V) := by
  unfold integral Column.finite
  exact weighted_sum _ _ (fun i j => Potential.increment hc hq j (H + (i:ℝ) • V) V)

def nonlinear (d : ℕ) (V : Layers A) := ∑ i ∈ range d, raw hc hq (i+1) V

theorem raw_eq (k : ℕ) (V : Layers A) :
    raw hc hq k V = ((k:ℝ)+1)⁻¹ • increment hc hq k V V := by
  rw [raw,increment,← map_smul]
  rfl

theorem homogeneous (k : ℕ) (H V : Layers A) (t : ℝ) :
    increment hc hq k (t • H) V = t^k • increment hc hq k H V := by
  rw [increment,increment,← map_smul]
  refine congrArg Update.Field.increment (funext fun s => ?_)
  rw [Pi.smul_apply,Potential.mixed,Potential.mixed,(vary_form hc hq s k).scale]
  rfl

theorem radial_order (hk : k ≤ d) (V : Layers A) :
    weighted d (fun i => increment hc hq k ((i:ℝ) • V) V) = raw hc hq k V := by
  simp only [weighted,homogeneous,smul_smul]
  rw [← sum_smul,power hk,raw_eq]

theorem radial (d : ℕ) (V : Layers A) :
    integral hc hq d 0 V = raw hc hq 0 V + nonlinear hc hq d V := by
  rw [integral_split]
  simp only [zero_add]
  refine (sum_congr rfl fun k hk => radial_order hc hq (mem_range_succ_iff.mp hk) V).trans ?_
  rw [sum_range_succ',add_comm,nonlinear]

theorem first (H V : Layers A) : increment hc hq 0 H V = raw hc hq 0 V := by
  rw [raw_eq,Nat.cast_zero,zero_add,inv_one,one_smul]
  refine congrArg Update.Field.increment (funext fun s => funext fun x => ?_)
  simp only [Potential.mixed,Update.vary,Meet.Coefficient.backward_apply,Meet.Taylor.zero]

def defect (z : Letters A) (d : ℕ) (H V : Layers A) :=
  ∑ j ∈ range d, weighted d (fun i => gap hc hq z j (H + (i:ℝ) • V) V)

theorem shifted_order (z : Letters A) (hk : k < d) (H V : Layers A) :
    center z (weighted d (fun i => Potential.increment hc hq (k+1) (H + (i:ℝ) • V) V)) =
    source hc hq z (k+1) (H+V) - source hc hq z (k+1) H -
      weighted d (fun i => gap hc hq z k (H + (i:ℝ) • V) V) := by
  have hu := layer (source_form hc hq z (k+1)) (by omega : k+1+1 ≤ d+1) H V
  rw [← hu]
  simp only [weighted,map_sum,map_smul,gap,smul_sub,sum_sub_distrib,sub_sub_cancel]
  rfl

theorem centered (z : Letters A) (d : ℕ) (H V : Layers A) :
    center z (integral hc hq d H V - raw hc hq 0 V) =
      stage hc hq z d (H+V) - stage hc hq z d H - defect hc hq z d H V := by
  rw [integral_split,sum_range_succ']
  simp only [first,weighted_const,add_sub_cancel_right,map_sum]
  rw [stage,stage,defect,← sum_sub_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => shifted_order hc hq z (mem_range.mp hi) H V

theorem radial_center (z : Letters A) (d : ℕ) (V : Layers A) :
    center z (integral hc hq d 0 V - raw hc hq 0 V) = stage hc hq z d V := by
  rw [radial,add_sub_cancel_left,nonlinear,map_sum]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Line
end
