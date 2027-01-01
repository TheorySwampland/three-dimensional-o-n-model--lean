module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion

/-! The raw magnetic reading of a label choice on a finite set of
sites is exactly its monomial in the physical instrument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)

open Reference.Observation (sine sine_bound)
open Letter.Packet.Field.Plane (mirrorField mirror_apply mirrorTest)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress (ConformalLaw)

variable {X t}

open Metric

variable {μ : FieldLaw 2} (s : Resolution) (hc : ConformalLaw μ Δ)
    (m : ℕ)
namespace Selected
open Expansion

variable (c : Selected X t) (S : Finset (Fin (s.count m))) (a : S → Index Q Δ p)

def width (a : S → Index Q Δ p) (i : S) := (c.probes (a i)).1

def direct (z : Copies (c.width s m S a)) : Input Δ :=
  (c.probes (a z.1)).2.input s hc m z.1 z.2

def array (j : Fin (Expansion.count (c.width s m S a))) : Input Δ :=
  c.direct s hc m S a ((Fintype.equivFin (Copies (c.width s m S a))).symm j)

def priceAt := ∏ i : S, (c.probes (a i)).2.factor

def rates (j : Fin (Expansion.count (c.width s m S a))) : Freq :=
  let z := (Fintype.equivFin (Copies (c.width s m S a))).symm j
  ((c.probes (a z.1)).2.frequency z.2).val

theorem reading_eq :
    reading ((c.instrument s hc).grid m) μ S a = c.priceAt s m S a *
      ∫ ω, ∏ j, sine (c.array s hc m S a j).frequency (ω (c.array s hc m S a j).physical)
        ∂μ.toMeasure := by
  rw [reading,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [monomial,c.evaluate_input s hc,prod_mul_distrib,priceAt]
  refine congrArg (_ * ·) ?_
  let e := Fintype.equivFin (Copies (c.width s m S a))
  let g := fun j => sine (c.array s hc m S a j).frequency (ω (c.array s hc m S a j).physical)
  rw [← e.prod_comp g,Fintype.prod_sigma]
  simp only [g,array,e,Equiv.symm_apply_apply]
  rfl

theorem reading_raw {A : Critical.Interaction.Kernel 2}
    {f : (Fin (Expansion.count (c.width s m S a)) → W) → ℝ}
    (hf : Separate f) (hμ : FirstZero.RegularLaw μ) (hm : RepresentsCompactMoments μ A)
    (h : Atomic t (c.array s hc m S a) A f) :
    c.priceAt s m S a * f (fun j => t.mode (c.array s hc m S a j).color
      (c.rates s m S a j) Δ) = reading ((c.instrument s hc).grid m) μ S a := by
  rw [c.reading_eq s hc]
  exact congrArg (_ * ·) (Expansion.raw t (c.array s hc m S a) (fun _ => rfl)
    (c.rates s m S a) (fun _ => rfl) hf hμ hm h)

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
