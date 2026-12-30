module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Translate
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! Rotate the normal to the time axis and center the two forecasts
at their own near planes. The level difference becomes the common
number of transfer steps. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along

noncomputable section

open Filter MeasureTheory StatisticalMechanics CenterPlane
open NonGaussian (betaChi)
open Planar.Recovery.Plane.Cone hiding reflect
open Planar.Recovery.Plane.Sheet.Mirror (half mean reflection reflected_square)
open Planar.Recovery.Plane.Sheet.Mirror.Time (project cross_inner future_project)
open Equator.Loop.Time.Light.Plane (Whole forward)
open Stiffness.Markov (upper lower level mirror reindex)
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2)
open Stress.Fixed.Construction.Transfer (reflect)
open scoped Topology InnerProductSpace ComplexConjugate

local notation "Ω" => SpinConfiguration 2

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν)
    {X Y : Ω → ℝ} {A : Set Site}

open QFTInfra.LatticeMaximalCorrelation (axisReflection signedPermutation)
open Stress.Fixed.Construction.Transfer (invariant)

variable (p : Equiv.Perm (Fin 3)) (l u : ℤ)

def chart (z : Site) : Site := Pi.single 0 (-l) + fun i => z (p i)

def turn (σ : Ω) : Ω := σ ∘ chart p l

include hν in
theorem turn_preserving : MeasurePreserving (turn p l) ν.toMeasure ν.toMeasure := by
  have hc := (NonGaussian.Threshold.reflected hν).1.cubic p (fun _ => 1) (fun _ => .inl rfl)
  have ht := hc.comp (Bond.shift_preserves hν (Pi.single 0 (-l)))
  convert ht using 1
  funext σ z
  change σ (chart p l z) = σ (Pi.single 0 (-l) + signedPermutation p (fun _ => 1) z)
  apply congrArg σ
  funext i
  change (Pi.single 0 (-l) : Site) i + z (p i) = (Pi.single 0 (-l) : Site) i + 1 * z (p i)
  rw [one_mul]

theorem turn_side {b : Bool} (z : Site) :
    chart p l z ∈ half b 0 0 ↔ z ∈ half b (p 0) l := by
  cases b
  · change (chart p l z) 0 ≤ 0 ↔ z (p 0) ≤ l
    rw [chart,Pi.add_apply,Pi.single_eq_same]
    omega
  change 0 ≤ (chart p l z) 0 ↔ l ≤ z (p 0)
  rw [chart,Pi.add_apply,Pi.single_eq_same]
  omega

include hν in
theorem turn_local {b : Bool} (hX : IsLocalL2 ν.toMeasure (half b (p 0) l) X) :
    IsLocalL2 ν.toMeasure (half b 0 0) (X ∘ turn p l) :=
  ⟨hX.measurable.comp (turn_preserving hν p l).measurable,
    hX.memLp.comp_measurePreserving (turn_preserving hν p l),
    fun _ _ h => hX.dependsOn fun z hz => h (chart p l z) ((turn_side p l z).mpr hz)⟩

theorem turn_reflect (σ : Ω) :
    turn p l (σ ∘ (Normal.axis 0).mirror 0) =
      turn p l σ ∘ (Normal.axis (p 0)).mirror (2*l) := by
  rw [Normal.axis_mirror,Normal.axis_mirror]
  funext z
  change σ (axisReflection 0 0 (chart p l z)) =
    σ (chart p l (axisReflection (p 0) (2*l) z))
  apply congrArg σ
  funext i
  by_cases hi : i = 0
  · subst i
    simp only [axisReflection,chart,Pi.add_apply,Function.update_self,Pi.single_eq_same]
    omega
  simp only [axisReflection,chart,Pi.add_apply,Function.update_of_ne hi,
    Function.update_of_ne (p.injective.ne hi)]

include hν in
theorem turn_price (hX : Measurable X) :
    reflect (Normal.axis 0) ν.toMeasure 0 (X ∘ turn p l) (X ∘ turn p l) =
      reflect (Normal.axis (p 0)) ν.toMeasure (2*l) X X := by
  have hm := (Normal.axis (p 0)).mirror_preserving (NonGaussian.Threshold.reflected hν).1 (2*l)
  refine Eq.trans ?_ (invariant (turn_preserving hν p l) (hX.mul (hX.comp hm.measurable)))
  exact integral_congr_ae (.of_forall fun σ => congrArg (X (turn p l σ) * ·)
    (congrArg X (turn_reflect p l σ)))

theorem turn_shift (j : Fin 2) (k : ℤ) {m : ℕ} (hm : (m:ℤ) = u-l) (σ : Ω) :
    QFTInfra.LatticeMaximalCorrelation.shift
      (Pi.single j.succ k + Pi.single 0 m) (Y ∘ turn p u) σ =
      QFTInfra.LatticeMaximalCorrelation.shift (Pi.single (p j.succ) k) Y (turn p l σ) := by
  apply congrArg Y
  funext z
  change σ (Pi.single j.succ k + Pi.single 0 (m:ℤ) + chart p u z) =
    σ (chart p l (Pi.single (p j.succ) k + z))
  apply congrArg σ
  funext i
  by_cases h : i = 0
  · subst i
    have hj := (Fin.succ_ne_zero j).symm
    simp only [chart,Pi.add_apply,Pi.single_eq_same,Pi.single_eq_of_ne hj,
      Pi.single_eq_of_ne (p.injective.ne hj)]
    omega
  by_cases hi : i = j.succ
  · subst i
    simp [chart]
  simp only [chart,Pi.add_apply,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne h,
    Pi.single_eq_of_ne (p.injective.ne hi),zero_add]

include hν in
theorem turn_pair (hX : Measurable X) (hY : Measurable Y)
    (j : Fin 2) (k : ℤ) {m : ℕ} (hm : (m:ℤ) = u-l) :
    (∫ σ, X σ * QFTInfra.LatticeMaximalCorrelation.shift (Pi.single (p j.succ) k) Y σ ∂ν.toMeasure) =
      ∫ σ, (X ∘ turn p l) σ * QFTInfra.LatticeMaximalCorrelation.shift
        (Pi.single j.succ k + Pi.single 0 m) (Y ∘ turn p u) σ ∂ν.toMeasure := by
  have h := (NonGaussian.Threshold.reflected hν).1.stationary (Pi.single (p j.succ) k)
  refine (invariant (turn_preserving hν p l) (hX.mul (hY.comp h.measurable))).symm.trans ?_
  exact integral_congr_ae (.of_forall fun σ => congrArg (X (turn p l σ) * ·)
    (turn_shift p l u j k hm σ).symm)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Along
