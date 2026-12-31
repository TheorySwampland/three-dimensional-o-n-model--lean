module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean.Source

/-! The homogeneous microscopic tilt gives a homogeneous
array of initial support activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean

open Filter
open scoped Topology


open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass Local)

open Stress.Fixed.Construction.Mesh.Root (embed)
open Support (Space Fiber Carrier)
variable {κ : Type} {F : Frame κ} {u v r : ℝ} {η θ : Wide} {X : Finset Site}

open scoped Classical
open ContinuousLinearMap (fst snd)
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ}

variable {C K : ℝ}

open Network.Eliminate (low)
open Calibration.High (Supply)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    (X₀ : Supply κ Q Δ p d u η)

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Bundle (Activity Sheet)
open Network.Flow.Slot (scale)
open Lag (Collar)

variable {M a β m w : ℕ} {H δ q P D : ℝ}

local notation "E" => Mass X₀.F u
local notation "L" => low Q Δ p
local notation "B" => X₀.F.ratio.val

open Precision.Count (Connected)
open Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Cluster.Scheme X₀.F u r H δ m a)


variable (o : Operations X₀.F r H δ η θ C)

def Operations.Covariant {F : Frame κ} (o : Operations F r H δ η θ C) :=
  ∀ (y : Site) (X Y : Finset Site) (e : Register.shift y X = Y)
    (hx : Connected H X) (hy : Connected H Y),
    Start.Insertion.Covariant e (o.insertion X hx) (o.insertion Y hy)

theorem seed_homogeneous (ho : o.Covariant) (hq : 1 ≤ q) (t : ℝ) (v : Sheet Site L)
    (hv : v ∈ Bundle.flat Site L) :
    (seed X₀ z g o hq).series.run t v ∈ Bundle.homogeneous X₀.F u r (q^2) := by
  have hw' (i j : Site) : (source X₀ z g).column i v = (source X₀ z g).column j v :=
    congrArg z.source (hv i j)
  apply Bundle.Expansion.homogeneous_run
  intro l y X Y e _
  have hc : Connected H Y ↔ Connected H X := by
    subst Y
    exact Register.connected_shift
  change (beginData X₀ z g o).terms Y l _ = Support.displace e ((beginData X₀ z g o).terms X l _)
  by_cases hx : Connected H X
  · have hy := hc.mpr hx
    rw [Bundle.StartData.terms,Bundle.StartData.terms,
      dite_eq_left (show (beginData X₀ z g o).keep Y from hy),
      dite_eq_left (show (beginData X₀ z g o).keep X from hx)]
    change Bundle.extend X₀.F r g.room Y
      (((o.insertion Y hy).recipe (source X₀ z g)).series l (fun _ => (t,v))) =
      Support.displace e (Bundle.extend X₀.F r g.room X
        (((o.insertion X hx).recipe (source X₀ z g)).series l (fun _ => (t,v))))
    rw [Bundle.displace_extend,(ho y X Y e hx hy).series_slide _ hw']
  rw [Bundle.StartData.terms,Bundle.StartData.terms,
    dite_eq_right (show ¬ (beginData X₀ z g o).keep Y from mt hc.mp hx),
    dite_eq_right (show ¬ (beginData X₀ z g o).keep X from hx)]
  exact (map_zero (Support.displace e)).symm


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Euclidean
end
