module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Scalar.Step

/-! On the recovered critical law the whole angular test follows
from the canonical neutral insertion. Only compression of the
resulting matrix on the positive generators is separate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert

open Critical
open Critical.Interaction hiding radius
open Filter MeasureTheory Stress
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Insertion.Radial hiding step
open Stress.Fusion.Odd
open Stress.Geometry
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {x y : Magnetic K Δ} {i j k : Fin 3}

open Neutral.Angular (step step_limit)



open Neutral (ground derivative Turns generated Axis)
open NonGaussian (betaChi)
open Crossing (Spectrum)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {μ : Spectrum} {e d : ℝ} {L : Bond.Line Q}
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hr : Bond.Recovers ν hS p)
    (ht : Current.BoundedTwist) (hq : Uniqueness.Realizes ν S p u Q)
    (r : Bond.Radial Q Δ μ) (hd : L.Dimension e) (hu : L.Dominates μ)
    (J : E →ₗᵢ[ℝ] Magnetic r.K Δ) (hc : ∀ x, J x ∈ neutral r.K Δ)
    (he : ∀ x, Eigen (magneticExtension r.K) Δ d (J x)) (h₀ : 0 < d) (hl : d ≤ e)
include hν hp hr ht hq hd hu hc he h₀ hl

theorem angular (i : Fin 3) (v w : Option E) (hw : fixed J i w) :
    let s := Neutral.Dipole.source J
    Tendsto (fun n => Neutral.even (matrix J d i n true) (matrix J d i n false)
      (Real.exp (n*Δ)) v w) atTop (𝓝 (ground s v * ground s w)) ∧
    Tendsto (fun n => Neutral.odd (matrix J d i n true) (matrix J d i n false)
      (2*Δ * Real.exp (n*(Δ+1))) v w) atTop
      (𝓝 (derivative s Δ d v * derivative s Δ d w)) := by
  have h := geometry hν hp hr hq r
  have hs := real_sector hν hS hp hq.cluster r h (full hν hp hr hq.cluster r)
  have hw' := Bond.cluster_wick hν hS hp hq.cluster
  obtain ⟨_,_,hC⟩ := Sphere.count hν hp hr ht
  refine limits J h (by linarith only [r.lower]) (by linarith only [r.upper]) hs
    (hC hq r (Δ+1)).1 ?_ ?_ ?_ v w hw
  · exact leg_real r h hw' J hc (pair i).1
  · exact leg_balanced hν hS hp hq.cluster r h hw' hd hu J hc he h₀ hl (pair_lt i).ne
  intro y b a ha ha'
  exact leg_response hν hS hp hq.cluster r h hw' hd hu J hc he h₀ hl (pair i).1 y b ha ha'

theorem axis {A : Set E} (R : Turns (generated A))
    (hR : ∀ i x, J (R.move i x) = Leg.flip r.K Δ i (J x))
    (hw : ∀ i n b, Nonempty (Neutral.Replica.Smooth (generated A) A (matrix J d i n b))) :
    Nonempty (Axis R A (Neutral.Dipole.source J) Δ d) := by
  have hx (i : Fin 3) (w : Option E) (hh : R.fixes i w) : fixed J i w := by
    cases w with
    | none => trivial
    | some x => exact (hR i x).symm.trans (congrArg J hh)
  have hf (i) (v w : Option E) (hw' : R.fixes i w) :=
    angular hν hp hr ht hq r hd hu J hc he h₀ hl i v w (hx i w hw')
  refine ⟨⟨matrix J d,fun i v w _ hw' => (hf i v w hw').1,
    fun i v w _ hw' => (hf i v w hw').2,?_⟩⟩
  exact fun i n b => (hw i n b).some.compress (Neutral.generates A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Leg.Insert
end
