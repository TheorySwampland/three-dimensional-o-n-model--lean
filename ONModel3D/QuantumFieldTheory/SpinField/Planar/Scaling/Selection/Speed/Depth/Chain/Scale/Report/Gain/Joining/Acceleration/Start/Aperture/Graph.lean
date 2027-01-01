module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Measure

/-! Apply the physical mask to the active reading at every cut, with the dual variation distributed over any prescribed physical region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Spherical.Atlas (chart north unit unit_pos unit_le pole_dist chart_dist)
open Selection.Letter.Period.Magnetic.Insertion (band band_measurable)
local notation "ρ" => QFTInfra.Foundation.radius
open Stress.Geometry (continuous_radius radius_smul)
open UniqueCFT.Rigidity.Profile (Vector)
open Filter MeasureTheory
open scoped Classical Topology

variable {y : Vector}

open Spherical
open Spherical.Atlas (area area_apply chart_change chart_continuous change openDomain)
open Spherical.Mixed (scale)
open Metric
open scoped ENNReal

variable {w : Atlas.Space}

open Selection.Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Short (locations)
open Network.Flow (Family Plain)
open Network.Flow.Room (socket)
open Network.Flow.Mark (Leg word)
open Finset
open Network.Flow.Joint.Density.Annulus (Total)
variable {J : Type} [CommRing J] [Algebra ℝ J] {v : Family}


open Spherical.Mixed (lift place induced)
open Spherical.Mixed.Magnetic (Valid Compatible)
open Network.Flow.Mark (Space)
open Chain (leafOf leaf_plain)

open Stitch (output output_match Matched Agreement Across across)
open Network.Flow (Fit)
open Network.Flow.Mark (Book)
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree (Branch Template)
open Spherical.Mixed (Graph)

variable {κ : Type} [Fintype κ] (b : Book κ) (D : Module.End J (κ → J))
    (L : Space J →ₗ[J] J) (K : Vector → Space J →ₗ[J] J)
    (C : Matrix κ κ J) (F : Network.Flow.Frame κ) (g : Graph)
    (E : Set Atlas.Space) (δ t : ℝ) (c : J) (z : Atlas.Space)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hy : y ∈ openDomain z w)


local notation "jac" => Subtype.val (scale z w y) ^ 3
local notation "jac₀" => algebraMap ℝ J (Subtype.val (scale z w y) ^ 3)
local notation "Y₀" => change z w y

def test (y : Vector) := Clip.test (sensor z δ t y) L (K y) c

def dual (y : Vector) : Matrix κ κ J := Matrix.of fun i j => normalized z E y • C i j

def tree (y : Vector) : Branch (Space J) ℕ :=
  output b D (dual C E z y) L (test L K δ t c z y) F g z (chart z y)

def root (y : Vector) :=
  (Template.read L (test L K δ t c z y)).root (tree b D L K C F g E δ t c z y)

def edge (m : ℕ) (y : Vector) :=
  (Template.read L (test L K δ t c z y)).edge (tree b D L K C F g E δ t c z y) m

def value (y : Vector) :=
  root b D L K C F g E δ t c z y +
    ∑ m ∈ markSet g.word, edge b D L K C F g E δ t c z m y

theorem value_eq (y : Vector) :
    value b D L K C F g E δ t c z y =
      (Template.read L (test L K δ t c z y)).total (tree b D L K C F g E δ t c z y) :=
  (Stitch.decompose ..).symm

variable {L K z F g} {d : ℝ}
    (hl : Compatible L (induced L z w) z w)
    (hk : Compatible (K y) (algebraMap ℝ J (Subtype.val (scale z w y) ^ 3) •
      induced (K (change z w y)) z w) z w)
    (hf : Fit F) (hp : g.Protected d F.ratio.val) (hd : 16*(F.protect*F.period) ≤ d)
    (hi : g.Internal d F.ratio.val)
    (h₁ : g.Clearance (d/2) F.ratio.val z) (h₂ : g.Clearance (d/2) F.ratio.val w)
include hz hw hy hl hk hf hp hd hi h₁ h₂

theorem matched :
    Matched z w jac₀ (tree b D L K C F g E δ t c z y)
      (tree b D L K C F g E δ t c w Y₀) := by
  have h : Agreement z w jac₀ L (test L K δ t c z y) (test L K δ t c w Y₀)
      (dual C E z y) (dual C E w Y₀) := by
    refine ⟨hl,compatible hz hw hy δ t c hl hk,fun i j => ?_⟩
    simp only [dual,Matrix.of_apply,← Algebra.smul_def,smul_smul,normalized_change hz hw hy]
  unfold tree
  rw [chart_change hz hw hy]
  exact output_match b D F _ h hf hp hd hi hz h₁ hw h₂

theorem root_change :
    jac • root b D L K C F g E δ t c w Y₀ = root b D L K C F g E δ t c z y := by
  have h := (matched b D C E δ t c hz hw hy hl hk hf hp hd hi h₁ h₂).root hl
    (compatible hz hw hy δ t c hl hk)
  rw [← Algebra.smul_def] at h
  exact h.symm

theorem edge_change (m : ℕ) :
    jac • edge b D L K C F g E δ t c w m Y₀ = edge b D L K C F g E δ t c z m y := by
  have h := (matched b D C E δ t c hz hw hy hl hk hf hp hd hi h₁ h₂).edge hl
    (compatible hz hw hy δ t c hl hk) m
  rw [← Algebra.smul_def] at h
  exact h.symm

theorem value_change :
    jac • value b D L K C F g E δ t c w Y₀ = value b D L K C F g E δ t c z y := by
  rw [value,value,smul_add,Finset.smul_sum,root_change b D C E δ t c hz hw hy hl hk hf hp hd hi h₁ h₂]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => edge_change b D C E δ t c hz hw hy hl hk hf hp hd hi h₁ h₂ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
