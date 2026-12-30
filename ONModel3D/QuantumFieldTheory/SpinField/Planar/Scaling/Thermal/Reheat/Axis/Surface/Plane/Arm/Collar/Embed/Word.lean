module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Embed.Codes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Collar.Embed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Diagonal

/-! Multiplication of two words is compatible with the magnetic
action on the actual thermal conditional root. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time
open Equator.Loop.Time.Light (Index mesh)
open Equator.Contact.Outer.Multiply
open Recovery.Plane.Hole (Reading)
open Surface.Plane.Arm.Law (root)
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)
open scoped Topology InnerProductSpace

export Recovery.Plane.Arm.Collar (Word pairFun pairFun_memLp dense_of_marks measurable_mark mark_le)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {π : ℕ → Ξ → SpinConfiguration 2}
    {G : Ξ → Field 2} {a : ℕ → Spacing} {U : Ultrafilter ℕ} {μ : FieldLaw 2} {X Y : Set ℂ}
    {C : Codes μ X Y} (w : Word ρ π G a U C)

/-- The product of two words, side by side. -/
def product [IsProbabilityMeasure ρ] {β : ℕ → Length.Band}
    (hπ : ∀ i, MeasurePreserving (π i) ρ (XY.freeState (β i)).toMeasure) (hG : MeasurePreserving G ρ μ.toMeasure)
    (v : Word ρ π G a U C) : Word ρ π G a U C where
  b i := Magnetic.multiply (w.b i) (v.b i)
  c i := Magnetic.multiply (w.c i) (v.c i)
  F z := w.F z * v.F z
  H z := w.H z * v.H z
  measurable_F := w.measurable_F.mul v.measurable_F
  measurable_H := w.measurable_H.mul v.measurable_H
  F_le z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (v.F_le _)).trans (w.F_le _)
  H_le z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (v.H_le _)).trans (w.H_le _)
  f φ := w.f φ * v.f φ
  g φ := w.g φ * v.g φ
  reads_b := Reads.multiply hπ hG w.reads_b v.reads_b
  reads_c := Reads.multiply hπ hG w.reads_c v.reads_c
  f_eq := w.f_eq.mul v.f_eq
  g_eq := w.g_eq.mul v.g_eq

theorem pairVector_mul (β : ℕ → Length.Band) (V : Ultrafilter Index) (a : ℕ → Spacing) (X Y : Set ℂ) (hd : Disjoint X Y)
    (b c b' c' : ℕ → Reading) :
    Magnetic.op V b (Magnetic.op V c (pairVector β V a X Y hd b' c')) =
      pairVector β V a X Y hd (fun i => Magnetic.multiply (b i) (b' i))
        (fun i => Magnetic.multiply (c i) (c' i)) := by
  have h := congrArg (fun T => T (Magnetic.op V c' (Light.Ultra.vector V (root β a X Y hd))))
    (Recovery.Plane.Arm.Diagonal.op_commute V c b').eq
  simp only [pairVector,Magnetic.op_multiply,mul_apply_eq_comp] at h ⊢
  rw [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Collar
end
