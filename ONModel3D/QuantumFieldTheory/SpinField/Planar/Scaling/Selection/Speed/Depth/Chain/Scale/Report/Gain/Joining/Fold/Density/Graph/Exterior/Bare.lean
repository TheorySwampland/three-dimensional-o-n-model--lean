module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Place
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Segment

/-! Read the tail and the empty exterior on the same unit sphere. The lower equation keeps the empty exterior contribution at every time slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Network
open Network.Flow (Frame Wide Tuning Symbol Weight)
open Fold.Time (Margin Flat)
open scoped Classical Topology _root_.Ring

variable {ι κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {α u : Wide} {δ θ : ℝ}
local notation "W₀" => (κ ⊕ Fin 1) → ℝ
local notation "G₀" => Fin r → ℝ
local notation "U₀" => Fin F.ends.count → ℝ
local notation "M₀" => (Fin r → ℝ) →L[ℝ] Fin r → ℝ

open Fold.Time
open Network.Flow (Hulled vacant)
open MeasureTheory

variable (h : Margin F δ) (s : F.Solvable ι N r o V)

def tail : Flat (Time.discount F δ) (F.tail N s.density rfl) :=
  h.tail N (h.located s).cell rfl

def bareSymbol : F.Quantity o (Fin 1 × Fin r) :=
  (F.exterior N s.density rfl (F.flat o) rfl Frame.shellsOnly Frame.measurable_shellsOnly
    Prod.snd measurable_snd 0 Weight.one).pull
    (fun p : Fin 1 × Fin r => ((vacant,Frame.unit),p.2)) .of_discrete

set_option maxHeartbeats 1500000 in
def bare : Flat (Time.discount F δ) (bareSymbol s) := by
  have he := h.exterior N (h.located s).cell s.motor.density_weight (F.flat o) rfl
    Frame.measurable_shellsOnly measurable_snd 0 Weight.one (measurable_extent F)
    (fun _ _ hy => ring_radius hy)
  exact (he.pull (fun p : Fin 1 × Fin r => ((vacant,Frame.unit),p.2)) .of_discrete).finite

def inverseSymbol : F.Quantity o ((κ ⊕ Fin 1) × (κ ⊕ Fin 1)) :=
  Symbol.bordered (F.propagator s.ladder rfl (F.flat o) rfl)
    (F.hollowed o) rfl rfl s.steady (fun _ => N.vacuum) s.empty

theorem old_reply :
    (h.located s).remote =
      (tail h s).reply (D := s.twin) (K := inverseSymbol s) rfl rfl rfl :=
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
