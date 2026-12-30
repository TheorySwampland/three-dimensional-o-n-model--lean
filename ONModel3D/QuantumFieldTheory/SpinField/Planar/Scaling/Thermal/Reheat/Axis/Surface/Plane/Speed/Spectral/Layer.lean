module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Spectral.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Spectrum.Layer

/-! The row transfer and transverse motion on the half-word
space for a reflection-positive spin law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Spectral

open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open Stress.Fixed.Construction.Mesh.Rotation.Spectrum
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open Critical NonGaussian MeasureTheory Filter
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

open Descent
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

namespace Lattice

open Stress.Fixed.Construction.Mesh.Rotation.Spectrum.Lattice (time_axis space_axis)

variable {ν : Grid.Law} (hν : IsReflectionPositiveState ν.toMeasure) (t : Fin 3)

abbrev Space := (gram hν t).Space

def time : Move (gram hν t) where
  f := HalfWord.shift (Spectrum.along t 1) (by simp)
  g := HalfWord.shift (Spectrum.along t 1) (by simp)
  adjoint w z := by
    have h := kernel_shift hν (Spectrum.along t 1) (t := t) (by simp)
      (by rw [time_axis]; simp) w z
    simp only [time_axis] at h
    exact h

def space (v : Site) : Move (gram hν t) where
  f := HalfWord.shift (across t v) (by simp)
  g := HalfWord.shift (across t (-v)) (by simp)
  adjoint w z := by
    have h := kernel_shift hν (across t v) (t := t) (by simp)
      (by rw [space_axis]; simp) w z
    simp only [space_axis] at h
    exact h

def field (i : Fin 2) : Move (gram hν t) where
  f := HalfWord.insert i
  g := HalfWord.insert i
  adjoint := kernel_insert ν i

def T := op (bounded hν t) (time hν t)
def U (v : Site) := op (bounded hν t) (space hν t v)
def M (i : Fin 2) := op (bounded hν t) (field hν t i)
def V := (gram hν t).vector

theorem T_apply (w : HalfWord t) :
    T hν t (V hν t w) = V hν t (w.shift (Spectrum.along t 1) (by simp)) :=
  op_vector _ _ _

theorem U_apply (v : Site) (w : HalfWord t) :
    U hν t v (V hν t w) = V hν t (w.shift (across t v) (by simp)) :=
  op_vector _ _ _

theorem time_pair (w z : HalfWord t) :
    (gram hν t).pair ((time hν t).f w) z = (form ν 1 w z : ℂ) := by
  have he (σ : SpinConfiguration 2) :
      moveSpin (Spectrum.along t 1) (σ ∘ axisReflection t 0) = σ ∘ axisReflection t (-1) := by
    funext x
    change σ (axisReflection t 0 (Spectrum.along t 1 + x)) = σ (axisReflection t (-1) x)
    congr 1
    ext j
    by_cases h : j = t <;> simp [axisReflection, Spectrum.along, h]; omega
  change kernel ν (w.shift (Spectrum.along t 1) (by simp)) z = _
  simp only [kernel, HalfWord.read_shift, he, form]

theorem T_positive : (T hν t).IsPositive := by
  apply op_positive (bounded hν t) (time hν t) rfl
  intro f
  simp only [time_pair]
  exact positive_complex hν (by decide : (0 : ℤ) ≤ 1) f

theorem U_star (v : Site) : star (U hν t v) = U hν t (-v) := by
  unfold U
  rw [op_star]
  apply Descent.ext (K := gram hν t)
  intro w
  rw [op_vector, op_vector]
  rfl

theorem U_zero : U hν t 0 = 1 := by
  apply Descent.ext (K := gram hν t)
  intro w
  change U hν t 0 (V hν t w) = (1 : Space hν t →L[ℂ] Space hν t) (V hν t w)
  have he : across t 0 = 0 := by ext j; by_cases h : j = t <;> simp [across, h]
  simp only [U_apply, he, HalfWord.shift_zero, one_apply_eq_self]

theorem U_add (v u : Site) : U hν t (v + u) = U hν t v * U hν t u := by
  apply Descent.ext (K := gram hν t)
  intro w
  change U hν t (v + u) (V hν t w) = (U hν t v * U hν t u) (V hν t w)
  rw [mul_apply_eq_comp, U_apply, U_apply, U_apply, HalfWord.shift_add _ _ _ _ _
    (by simp)]
  simp only [across_add]

theorem U_update (v : Site) : U hν t (Function.update v t 0) = U hν t v := by
  apply Descent.ext (K := gram hν t)
  intro w
  change U hν t (Function.update v t 0) (V hν t w) = U hν t v (V hν t w)
  simp only [U_apply, across, Function.update_idem]

theorem commute (v : Site) : Commute (T hν t) (U hν t v) := by
  rw [commute_iff_eq]
  apply Descent.ext (K := gram hν t)
  intro w
  change (T hν t * U hν t v) (V hν t w) = (U hν t v * T hν t) (V hν t w)
  simp only [mul_apply_eq_comp, T_apply, U_apply]
  rw [HalfWord.shift_add _ _ _ _ _ (by simp), HalfWord.shift_add _ _ _ _ _ (by simp)]
  simp only [add_comm (Spectrum.along t 1)]

theorem power (n : ℕ) (w : HalfWord t) :
    (T hν t ^ n) (V hν t w) = V hν t (w.shift (Spectrum.along t n) (by simp)) := by
  induction n with
  | zero =>
    have he : Spectrum.along t 0 = 0 := by simp [Spectrum.along]
    simp only [pow_zero, one_apply_eq_self, Nat.cast_zero, he, HalfWord.shift_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, T_apply, HalfWord.shift_add _ _ _ _ _ (by simp; omega)]
    simp only [← along_add, Nat.cast_succ, add_comm (1 : ℤ)]

theorem shift (v : Site) (hv : 0 ≤ v t) (w : HalfWord t) :
    (T hν t ^ (v t).toNat * U hν t v) (V hν t w) = V hν t (w.shift v hv) := by
  rw [mul_apply_eq_comp, U_apply, power, HalfWord.shift_add _ _ _ _ _ (by simp)]
  simp only [Int.toNat_of_nonneg hv, split_site]

/-- The layer is built from the original spin law on the full lattice. -/
def layer : Layer ν t (Space hν t) where
  T := T hν t
  U := U hν t
  M := M hν t
  V := V hν t
  dense := by
    rw [V, Vacuum.Gram.span_vector]
    exact Vacuum.Gram.dense_domain _
  pair := (gram hν t).inner_vector
  T_positive := T_positive hν t
  T_norm := op_norm _ _
  U_zero := U_zero hν t
  U_add := U_add hν t
  U_star := U_star hν t
  U_update := U_update hν t
  commute := commute hν t
  M_star i := op_star (bounded hν t) (field hν t i)
  M_norm i := op_norm _ _
  shift := shift hν t
  insert i w := op_vector _ _ _

end Lattice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Spectral
end
