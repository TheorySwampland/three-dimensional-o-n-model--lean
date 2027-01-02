module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Fee

/-! Sum the local cancellation over all actual pins of a marked word. The counterterm can diverge along the cutoff sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

open Network Network.Flow
open Network.Flow.Mark (Book Space word Leg)
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Insertion
open Letter.Period.Magnetic.Insertion.Tree.Route (hit)
open Letter.Period.Magnetic.Insertion.Chain (up down any_cut)
open Letter.Period.Magnetic.Insertion.Tree.Route.Remote (count_left count_right count_drop)
open Network.Flow.Room (Cut Proper)
open Finset Filter
open scoped Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J] [Fintype κ]
    (b : Book κ) (L : Space J →ₗ[J] J) (K : Point 2 → Space J →ₗ[J] J)
    (D : Module.End J (κ → J)) (C : ℕ → Point 2 → Matrix κ κ J)
    {F : Network.Flow.Frame κ} (N : Tuning κ) (z : Spherical.Atlas.Space)
    {w : Family} {n : ℕ} {a : Fin w.1} {g : Sphere}
    (hf : Fit F) (he : F.ends = b.ends) (hp : Slot.Placement F (1/3))
    (c : ℕ → J)

local notation "t₀" => Clip.width F N
local notation "k₀" => (fun j y => sensor z (t₀ j) (t₀ j) y)
local notation "K₀" => (fun j y => test L K (t₀ j) (t₀ j) (c j) z y)
local notation "P₀" => (fun y => Chain.root b L (K y) D y 0 (F := F))
local notation "R₀" => (fun j y => Chain.root b L (K₀ j y) D y (C j y) (F := F))

open Weak (Approach)
open MeasureTheory
open Network.Flow.Room (socket)
open Network.Flow.Joint.Density.Annulus (Total)
variable {Ω : Set (Point 2)} (hΩ : MeasurableSet Ω) (hz : ‖z‖ = 1)

local notation "A₁" => (fun j y => Clip.score (k₀ j y) w)
local notation "A₂" => (fun j y => Clip.score (Clip.charge F N j y) w)

omit [Fintype κ] in
include hΩ hz in
theorem charge_cancel (hw : WholePins F N Ω w) :
    Approach Ω (fun j y => Clip.cost (c j) (A₁ j y) - Clip.cost (c j) (A₂ j y)) 0 := by
  let f (j : ℕ) (y : Point 2) (l : Leg) := normalized z (cap z (t₀ j) l) y
  let g (j : ℕ) (y : Point 2) (i : Fin w.1) :=
    Clip.fee (f j y) (w.2 i) • (-c j) - Clip.fee (Clip.adjust F N y) (w.2 i) • (-c j)
  have hg (i : Fin w.1) : Approach Ω (fun j y => g j y i) 0 := by
    have he' := hw i
    unfold g
    cases he : w.2 i with
    | inl l =>
      rw [he] at he'
      exact pin_cancel N z (fun j => -c j) hΩ hz l (he' rfl)
    | inr _ =>
      refine Approach.zero.congr (.of_forall fun j => .of_forall fun y => ?_)
      simp [Clip.fee]
  have hs := Approach.sum univ (fun i _ => hg i)
  rw [sum_const_zero] at hs
  refine hs.congr (.of_forall fun j => .of_forall fun y => ?_)
  dsimp only [g]
  rw [sum_sub_distrib,← Finset.sum_smul,← Finset.sum_smul,smul_neg,smul_neg]
  simp only [Clip.cost,Clip.score_snd]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
