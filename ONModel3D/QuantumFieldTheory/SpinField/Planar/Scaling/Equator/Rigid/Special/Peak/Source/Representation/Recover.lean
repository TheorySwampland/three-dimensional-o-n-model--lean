module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Contact
import Mathlib.Tactic.Positivity

/-! A weighted bound on directions vanishing at both sites determines the complete diagonal representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology ContDiff

open Motion
open Diagonal (price)
open Equator.Quiet.Sphere (chord)
open Equator.Quiet.Sphere renaming weight → density, weight_pos → density_pos

open Insertion (plateau regularPart)

structure Bounds (P : LengthPair) (d T ε C : ℝ) : Prop where
  nonneg : 0 ≤ C
  plateau : ∀ z, ε < chord 0 z →
    |Cap.slope (unitField P d) d T z (Insertion.plateau ε)| ≤ density 3 z * C
  bound : ∀ z, ε < chord 0 z → ∀ f, Vanishes z f →
    |Cap.slope (unitField P d) d T z f| ≤ ∫ q, |f q| * price C z q

structure Measured (P : LengthPair) (d T ε : ℝ) : Prop where
  mass : Measurable (fun z => reading P d T ε z (plateau ε))
  sample : ∀ n, Measurable (fun p : Point 2 × Point 2 =>
    reading P d T ε p.1 (damp p.1 * Representation.sample n p.2))

variable {P : LengthPair} {d T ε C : ℝ}

theorem recover (hp : DifferentiablePair P) (hd : d ≠ 0) (hT : 0 < T)
    (hε : 0 < ε) (hm : Measured P d T ε) (hb : Bounds P d T ε C) :
    Diagonal.Representation (unitField P d) d T ε C
      (fun z => body z (reading P d T ε z)) (fun z => reading P d T ε z (plateau ε)) := by
  have hv (z : Point 2) := control hp hd hT hε hb.nonneg (hb.bound z)
  have hk := body_measurable hm.sample
  refine ⟨hε,hb.nonneg,hk,hm.mass,?_,fun z => (hv z).selects.1,?_,?_⟩
  · intro z
    rcases lt_or_ge ε (chord 0 z) with hz|hz
    · rw [reading,abs_mul,abs_of_nonneg (Cap.outside_mem _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Cap.outside_mem ε z).2).trans
        (hb.plateau z hz)
    rw [reading_zero hε hz,abs_zero]
    exact mul_nonneg (density_pos _ _).le hb.nonneg
  · exact fun z hz => body_zero z (reading_zero hε hz P d T)
  intro z f hf h₀
  rcases lt_or_ge ε (chord 0 z) with hz|hz
  · exact (hv z).resolve (Measurable.of_uncurry_left (f := fun z => body z (reading P d T ε z)) (x := z) hk) hε hz.le hf h₀
  simp [Cap.outside_zero hε hz,body_zero z (reading_zero hε hz P d T),
    reading_zero hε hz,regularPart]

theorem represented (hp : DifferentiablePair P) (hd : d ≠ 0)
    (hm : ∀ T > 0, ∀ ε > 0, Measured P d T ε)
    (hb : ∀ T > 0, ∀ ε > 0, ∃ C, Bounds P d T ε C) :
    Lattice.Represented (unitField P d) d := by
  intro T hT ε hε
  obtain ⟨C,hC⟩ := hb T hT ε hε
  exact ⟨_,_,C,recover hp hd hT hε (hm T hT ε hε) hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation
end
