module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Panel

/-! The right inverse moves one level down and reads only the parent in the prescribed region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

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

namespace Panel

variable {X₀ z g o hp curve}
variable (Y : Panel X₀ z g o hp curve M P D) {t : ℝ}

open Stress.Fixed.Construction.Mesh.Root
open Precision.Circuit (Supported)
variable {N : ℕ}

theorem moving (W : ℕ → Finset Site)
    (hw : ∀ j < N, ∀ i, i ∈ W j ↔ Block.index 0 m i ∈ W (j+1)) :
    Moving Y.operator N (fun j => withinGraph X₀.F u r q (W j))
      (fun j => withinSites L (W j)) := by
  have insertAt (j : ℕ) (v : Input) (hv : v ∈ withinSites L (W j)) :
      Y.d₀.S j v ∈ withinSites E (W j) := by
    rw [Y.insert]
    intro i hi
    change X₀.m.S (v i) = 0
    rw [hv i hi,map_zero]
  constructor
  · intro j _ x hx i hi
    have hx' : Supported q (W j) x := hx
    change Y.d₀.Q j x.1 i = 0
    rw [Y.read,Bundle.repeat_apply,id_eq,hx'.home hi,map_zero]
  · intro j _ v hv
    exact graph_single (insertAt j v hv)
  · intro j hj v hv
    change (Y.d₀.A j (Y.d₀.S j v),0) + Y.R 0 ∈ withinGraph X₀.F u r q (W (j+1))
    rw [map_zero,add_zero,Y.advance,Bundle.forward]
    apply graph_single
    intro i hi
    rw [Bundle.Blocks.advance_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have h₀ : (Bundle.lattice m).child k i ∉ W j := by
      intro h
      have hi' : (Bundle.lattice m).parent ((Bundle.lattice m).child k i) ∈ W (j+1) :=
        (hw _ hj _).mp h
      exact hi (by rwa [(Bundle.lattice m).same] at hi')
    rw [insertAt j v hv _ h₀,map_zero]
  · intro j hj v hv i hi
    obtain ⟨R₀,hR⟩ := Y.sites.back j
    change Y.d₀.R j v i = 0
    rw [hR,Bundle.repeat_apply]
    change R₀ (v (Block.index 0 m i)) = 0
    rw [hv _ (mt (hw _ hj i).mpr hi),map_zero]
  intro v hv
  change (Y.d₀.J v,0) ∈ withinGraph X₀.F u r q (W 0)
  rw [Y.menu]
  apply graph_single
  intro i hi
  change z.Y.J (v i) = 0
  rw [hv i hi,map_zero]

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
