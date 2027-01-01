module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Orbit.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Constant

/-! Taking equal data at all children defines a finite-dimensional parent row. A local right inverse is therefore the true inverse of that row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel

open Filter Acceleration
open Acceleration.Euclidean (Program Inputs seriesAt seed tilt tilt_bound BlockDepth Operations seed_homogeneous)
open scoped Topology

open scoped Classical ENNReal
open Network Network.Flow
open Network.Flow.Slot (Mass)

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
open Acceleration.Menu (Column Signal)
variable {σ T : ℝ} {j i b k : ℕ} {A : Type} [Fintype A]
    {s : Signal A X₀.F u Δ σ} {h : Slot.Room X₀.F u θ (X₀.F.ratio.val^3)}
    {hw : η.val ≤ θ.val}
    (z : Column X₀ s h hw r m j i b k C T)
    (g : Acceleration.Cluster.Scheme X₀.F u r H δ m a)

open Recovery.Letter (Word)

variable (o : Program X₀.F r H δ η θ C)
    (hp : Acceleration.Cluster.Paid X₀.F η a m H ((X₀.F.ratio.val^(a+n))^(3-d)) q)
    (curve : ℝ → Table.Map X₀.F.Tone)

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 900000

local notation "Input" => Sheet Site L
local notation "Output" => Activity X₀.F u r

variable {X₀ z g o hp curve}
variable (Y : Panel X₀ z g o hp curve M P D) {t : ℝ}
    {N ℓ : ℕ} {U : Finset Site}


open Network.Eliminate (bandTurn)
open Calibration.Symmetry
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Letter.Period.Magnetic.Packing (Grid)
open Critical
variable {sp : Spectrum Q Δ} {ρ : Group3 →* Equiv.Perm A} (he : Equivariant sp X₀ z ρ)
    (ht : Transforms η (X₀.m.lift n))
local notation "τ" => bandTurn sp.system sp.orthogonal

def parentRow : L →L[ℝ] L :=
  X₀.m.Q.comp ((Y.collar.step X₀.m m n).comp X₀.m.S)

theorem inverse_right (j : ℕ) (R : L →L[ℝ] L)
    (hr : Y.d₀.R j = Bundle.repeatAlong (Bundle.lattice m).parent R) (x : L) :
    Y.parentRow (R x) = x := by
  have hh := congrArg (fun v : Sheet Site L => v 0) (Y.d₀.right j (constantSheet L x))
  simp only [Y.read,Y.insert,Y.advance,hr,Bundle.repeat_apply,id_eq,
    Bundle.forward,Bundle.Blocks.advance_apply] at hh
  unfold parentRow
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,Lag.Collar.step_apply]
  exact hh

theorem row_injective : Function.Injective Y.parentRow := by
  obtain ⟨R,hR⟩ := Y.sites.back 0
  exact LinearMap.injective_iff_surjective.mpr
    (show Function.Surjective Y.parentRow.toLinearMap from fun x => ⟨R x,Y.inverse_right 0 R hR x⟩)

include he ht in
theorem row_turn (g : Group3) (x : L) :
    Y.parentRow (τ g x) = τ g (Y.parentRow x) := by
  unfold parentRow
  simp only [ContinuousLinearMap.comp_apply,Lag.Collar.step_apply]
  exact he.query g _ _ (paired_grid X₀.h Y.collar g
    (v := fun _ : Grid m => X₀.m.lift n (X₀.m.S x))
    (z := fun _ : Grid m => X₀.m.lift n (X₀.m.S (τ g x)))
    (fun _ => ht _ _ _ (he.sectionMap g x)))

include he ht in
theorem inverse_turn (j : ℕ) (R : L →L[ℝ] L)
    (hr : Y.d₀.R j = Bundle.repeatAlong (Bundle.lattice m).parent R)
    (g : Group3) (x : L) : R (τ g x) = τ g (R x) := by
  apply Y.row_injective
  rw [Y.row_turn he ht,Y.inverse_right j R hr,Y.inverse_right j R hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local.Panel
end
