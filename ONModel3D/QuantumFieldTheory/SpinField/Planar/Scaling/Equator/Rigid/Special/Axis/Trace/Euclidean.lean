module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace.Symbol
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Reading.Slice
import Mathlib.Tactic.Ring

/-! At positive time separation the actual plane pair is a product
of two plane waves and one heat weight, integrated in the joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace

open Critical Collision MeasureTheory NonGaussian
open Critical.Rotation (EnergyPoint Plane)
open NonGaussian.Harmonic.Spectrum (Law place)
open Turn (origin)
open Boost (wave)
open Reading (event heat)
open scoped ComplexConjugate

def atom (n : ℕ) (x a : Plane) (z : EnergyPoint) :=
  (bump n x a : ℂ) * wave (origin (0,a) z)

def weight (s : ℝ) (n m : ℕ) (x y : Plane) (p : Plane × Plane) (z : EnergyPoint) :=
  (heat s z : ℂ) * (conj (atom n x p.1 z) * atom m y p.2 z)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {σ : Measure EnergyPoint} {s : ℝ}

theorem point (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (h : Law (spatial Q) σ) (hs : 0 < s) (a b : Plane) :
    (Magnetic.kernel Q 2 ![0,0] ![event.symm (0,a),event.symm (s,b)] : ℂ) =
      ∫ z, (heat s z : ℂ) * (conj (wave (origin (0,a) z)) * wave (origin (0,b) z)) ∂σ := by
  have hn : event.symm (0,a) ≠ event.symm (s,b) := fun hh =>
    hs.ne (congrArg Prod.fst (event.symm.injective hh))
  have hd : event.symm (s,b) - event.symm (0,a) = place s (b-a) := by
    rw [← map_sub,Prod.mk_sub_mk,sub_zero]
    rfl
  rw [Reading.pair_difference hν hS hp hQ hn,hd,← Reading.delay_real h (b-a) hs,Reading.delay]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simpa only [sub_zero,Complex.ofReal_zero,mul_zero,add_zero] using
    Reading.signal_realTime s (0,a) (0,b) z

theorem weighted (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (h : Law (spatial Q) σ) (hs : 0 < s)
    (n m : ℕ) (x y : Plane) (r : Plane × Plane) :
    ((Magnetic.kernel Q 2 ![0,0] ![event.symm (0,r.1),event.symm (s,r.2)] *
      bump n x r.1 * bump m y r.2 : ℝ) : ℂ) = ∫ z, weight s n m x y r z ∂σ := by
  rw [Complex.ofReal_mul,Complex.ofReal_mul,point hν hS hp hQ h hs,← integral_mul_const,
    ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [weight,atom,map_mul,Complex.conj_ofReal]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Trace
end
