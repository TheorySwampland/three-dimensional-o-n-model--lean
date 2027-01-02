module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Reset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Dynamic.Gram

/-! Use the original model and the same spatially varying formal Gram inverse throughout the shell calculation. At a fixed site, changing the point unit is an exact identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch

open Finset Network Network.Flow
open Flow.Mark (Space Book)
open Flow.Mark.Book (sphere)
open Reconcile.Dynamic (packet erase)
open scoped Matrix Classical

variable {κ J : Type} [CommRing J] [Algebra ℝ J]
    (F : Frame κ)

open Critical Reference WordJet PowerSeries
open QFTInfra.Foundation (Point)
open Room (leafAt ClearAt)
open Reconcile.Dynamic (dual)
open TreeJet (Model)

variable {A I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype A]
    (N : Tuning κ) (mark : Fin 2 → A → ℝ) (U : ℤ → Expansion ℕ A X)
    (s j : ℕ) (x : X) (site : Point 2 → I)

def measured
    (X₀ : Sphere → Fin 2 → Space Direction)
    (m : Sphere → ℕ → Fin 2 → Fin 2 → Bool → Direction) : Column Direction where
  ratio g := Ratio.physical F mark U s j x (phase F N g) F.long
  point g d := Flow.Mark.word Direction (leafAt F N g d)
  arm := X₀
  pair := m

variable [Fintype κ] [DecidableEq κ] [Fintype I] {F} (b : Book κ)
    (Q : Model (I → A)) (hf : Fit F) (hp : Flow.Slot.Placement F (1/3))
    {O : Flow.Family} {g : Sphere} (hc : ClearAt F O g)
    (X₀ : Sphere → Fin 2 → Space Direction)
    (m : Sphere → ℕ → Fin 2 → Fin 2 → Bool → Direction)

local notation "V" => letter F mark U s j x site
local notation "L" => Limb.reader Q V
local notation "G" => dual b L
local notation "R" => reader b L G hf hc
local notation "u" => measured F N mark U s j x X₀ m

include hp

set_option maxHeartbeats 1200000 in
theorem measured_shell (a : Color Direction) (c : Fin 2) (T : ℕ)
    (hu : ∀ n < T,
      constantCoeff (Ratio.weight F mark U s j x (phase F N (F.sink n g)) F.long) ≠ 0) :
    R (column F u a g c T) = ∑ n ∈ range T, shell F b L G R u a g c n (T-n) := by
  refine finite b G (Limb.place V) ?_ hf hc u a c T ?_
  · intro z z' h
    rw [Limb.reader_apply,Limb.reader_apply,h]
  intro n hn d
  have he := point_change F N mark U s j x site hp (F.sink n g)
    (Room.power_bottom hc.power n) (hu n hn) d
  rw [sink_add] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch
end
