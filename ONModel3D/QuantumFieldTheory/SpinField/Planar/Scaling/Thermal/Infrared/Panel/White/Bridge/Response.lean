module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Stripe

/-! Use the same law of exact records on both sides of a separator.
A decision on the right needs control of the left-hand transfer,
and reversing the decision needs its right-hand counterpart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White

open Critical NonGaussian Scaling MeasureTheory Filter QFTInfra.Foundation
open Scaling.Equator.Window Stress.Fixed Stress.Fixed.Construction.Displacement
open Report StatisticalMechanics UniqueCFT.Entropy
open White.Predict (Coord vector)
open Gap.Report (Test)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

namespace Bridge

open StatisticalMechanics.PhaseDiagram
open Screen (output)

variable {ι : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

def Replaces (ν : ProbabilityMeasure Ω) (X : ℝ) (Y : Ramp.Panel)
    (ρ : ProbabilityMeasure ι) (A : ι → Finset Site) (e : ℝ) (P : Finset Site) : Prop :=
  ∀ f : Ω → ℝ, Test f 1 → DependsOn f (P : Set Site) → Transfers ν X Y ρ A e f

variable {β : Length.Band} {r : ℕ} {N M u : ℝ} {P Q : Finset Site}
    {ρ : ProbabilityMeasure ι} {A : ι → Finset Site} {Y L V : Ramp.Panel}

local notation "ν" => XY.freeState β

omit [Fintype ι] [MeasurableSingletonClass ι] in
theorem Covers.symm (h : Covers β r M N ρ A P Q) : Covers β r M N ρ A Q P := by
  intro L V hL hV
  refine le_trans (le_of_eq ?_) (h V L hV hL)
  apply congrArg ((16:ℝ) * ·)
  exact integral_congr_ae (.of_forall fun _ => by dsimp only [Residue]; rw [cmi_symm])

theorem Covers.exposes (h : Covers β r M N ρ A P Q) (hd : Disjoint P Q)
    (hn : 0 < N) (hu : N⁻¹ ≤ u) (hu' : u ≤ 1)
    (ht : Replaces ν (boxSum ν r) Y ρ A (u^2) P)
    (hl : L.Fits P M) (hv : V.Fits Q M) :
    Exposes ν (boxSum ν r) L V Y (4*u) (u^2) := by
  have hν := XY.freeState_free (Length.in_band β.property).1.le
  have hLV : Disjoint L.support V.support := hd.mono hl.1 hv.1
  have hn' := (inv_pos.mpr hn).le
  exact by_residue (hn'.trans hu) hu'
    (fun i => nonneg hν hLV _ (A i)) ((h L V hl hv).trans (pow_le_pow_left₀ hn' hu 2))
    (fun i => pair hν hLV (A i))
    (fun F hF => ht _ (Screen.test _ hF) (Screen.support _ F hl.1))

end Bridge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White
end
