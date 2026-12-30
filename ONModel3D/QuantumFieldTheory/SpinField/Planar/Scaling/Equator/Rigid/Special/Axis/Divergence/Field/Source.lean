module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Component
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Decay

/-! The stress in event coordinates is a source for the closed one-form. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation
open Recovery.Plane (Realization)
open Equator.Loop.Time
open Light.Plane (nested_le)
open Stress StatisticalMechanics.PhaseDiagram
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hV : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "E" => Light.Plane.Hilbert hν (nested_le U hV) (ht.mono_left hu)
local notation "τ" => Light.Plane.time hν (nested_le U hV) (ht.mono_left hu)
local notation "Ω" => Light.Plane.origin hν (nested_le U hV) (ht.mono_left hu)
local notation "R" => plane hν hV (ht.mono_left hu)

variable {n : ℕ → ℕ} {W : Grid.Window} {Y : Grid.Marks} {k : ℕ} {hk : 1 ≤ (k:ℝ)} {A η d B : ℝ}

/-- The flux is the divergence of the sheet of stress components. -/
theorem flux_source (K : Comparison ν W Y k hk A η d B) (hp : p ≠ 0) (hn' : Tendsto n atTop atTop)
    (hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p) :
    Radial.Source τ R (flux r hν hS ha hl hn hu hV ht he W Y k hk A)
      (sheet r hν hS ha hl hn hu hV ht he W Y k hk A) where
  orbit i j := stress_orbit r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ _ _
  divergence j b hb := by
    let T := stress r hν hS ha hl hn hu (nested_le U hV) ht he W Y k hk A
    let x := point (b,0)
    let l := Equiv.swap 1 2 j
    have hT : ∀ i j, DifferentiableAt ℝ (fun y => T y i j) x :=
      stress_differentiable r hν hS ha hl hn hu hV ht he K hp hn' hl' hQ hb
    let D (i : Fin 3) := fderiv ℝ (fun y => T y i l) x (Pi.single i 1)
    have hD : divergence T x (Pi.single l 1) = ∑ i, D i := by
      rw [divergence_eq hT]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single l (fun j _ hj => by rw [Pi.single_eq_of_ne hj,zero_smul]) (by simp),
        Pi.single_eq_same,one_smul]
    have hd (i : Fin 3) : HasDerivAt (fun s : ℝ => T (x + s • Pi.single i 1) i l) (D i) 0 :=
      (hT i l).hasFDerivAt.hasLineDerivAt (Pi.single i 1)
    refine hD.trans ?_
    rw [← Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2) D,Fin.sum_univ_succ]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · have h₀ : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
      unfold sheet
      rw [h₀]
      exact ((hd 0).congr_of_eventuallyEq (.of_forall fun s =>
        congrArg (fun y => T y 0 l) (point_time (b,0) s))).deriv.symm
    · refine ((hd (Equiv.swap 1 2 i.succ)).congr_of_eventuallyEq (.of_forall fun s => ?_)).deriv.symm
      have hs := point_side (b,0) i s
      simp only [zero_add] at hs
      exact congrArg (fun y => T y (Equiv.swap 1 2 i.succ) l) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
