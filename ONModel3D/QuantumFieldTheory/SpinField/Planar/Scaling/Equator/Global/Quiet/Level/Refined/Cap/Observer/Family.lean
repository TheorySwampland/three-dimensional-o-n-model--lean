module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Pose.Read

/-! Use the reciprocal relative radius as a parameter for enclosing disks. Each physical measurement gives such a family and the smaller parameters are radial contractions of the larger ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Critical Critical.Interaction Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open Scalar (Test)
open Pose (near)
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {c Δ T R r t : ℝ} {w : ℂ} {a : Test Q c} {d : Scalar.Law Q c Δ}
open NonGaussian (betaChi)
open Selection.Letter.Packet.Field
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Channel (output record)
open Cayley (Far)
open Stress.Insertion.Radial (flow flow_symm UnitRadius)
open Plane.Vertex (Joint chart chart_outer chart_inside chart_inward)
variable (s : Radial.System Q Δ) (h : Joint Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "fₜ" => flow (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ

open Stress.Shear.Net
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {j : space Q →ₗᵢ[ℂ] H} {u v : Uniqueness.Rank.Radial.Wall.Read.space Q Δ} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
local notation "T₀" => Disk.toDisk d.scales d.conformal d.plane one_pos

open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion)
open Scalar (generated generators Placement)
variable {s} {P : Mode.Embedding s d j} {G : Ground H} {U : Motion H}
    {k : Keeps Q Level.Even.Sign.antipode}
local notation "K₀" => generated (generators j c)

local notation "C₀" => Mode.core s c
variable {x y z : H} {W : Test Q c → ℂ} {hr : 0 < r} {hR : 0 < R}

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow)
open Thermal.Dose.Transport.Physical (Heats radial)
variable {J : Conjugation H} {l : Flow (Motion H)} {p' : ℝ → H →L[ℂ] H}
    (g : Placement G j U d k) (hh : Heats J l p')
local notation "A₀" => radial J l p'

variable {D : ℝ} {X : ℝ → H} {hD : 0 < D}


def Family (P : Mode.Embedding s d j) (W : Test Q c → ℂ)
    (w : ℂ) {D : ℝ} (hD : 0 < D) (X : ℝ → H) : Prop :=
  ∀ r : ℝ, ∀ hr : r ∈ Ioo (0:ℝ) 1, Normal P W w (div_pos hD hr.1) (X r)

def Compatible (J : Conjugation H) (l : Flow (Motion H)) (p' : ℝ → H →L[ℂ] H)
    (X : ℝ → H) : Prop :=
  ∀ r ∈ Ioo (0:ℝ) 1, ∀ R ∈ Ioo (0:ℝ) 1, r ≤ R → X r = radial J l p' (r/R) (X R)

theorem family (P : Mode.Embedding s d j) (hD : 0 < D) (hW : Pose.Across d w D W) :
    ∃ X, Family P W w hD X := by
  have f (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) :
      ∃ x, Normal P W w (div_pos hD hr.1) x :=
    normal P (hW.outside _ ((lt_div_iff₀ hr.1).mpr (mul_lt_of_lt_one_right hD hr.2))
      (div_pos hD hr.1))
  classical
  exact ⟨fun r => if hr : r ∈ Ioo (0:ℝ) 1 then (f r hr).choose else 0,
    fun r hr => by simpa only [dite_eq_left hr] using (f r hr).choose_spec⟩

theorem ratio (hr : r ∈ Ioo (0:ℝ) 1) (hR : R ∈ Ioo (0:ℝ) 1) (he : r ≤ R) :
    r/R ∈ Ioc (0:ℝ) 1 := ⟨div_pos hr.1 hR.1,(div_le_one hR.1).mpr he⟩

include g h hh in
theorem Family.compatible (f : Family P W w hD X)
    (hA : ∀ t, ∀ ht : t ∈ Ioc (0:ℝ) 1, Mode.Action d j ht (A₀ t)) :
    Compatible J l p' X := by
  intro r hr R hR he
  apply (f R hR).heat h g hh (f r hr) (ratio hr hR he) (hA _ _)
  rw [← mul_div_assoc,div_mul_cancel₀ _ hr.1.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
