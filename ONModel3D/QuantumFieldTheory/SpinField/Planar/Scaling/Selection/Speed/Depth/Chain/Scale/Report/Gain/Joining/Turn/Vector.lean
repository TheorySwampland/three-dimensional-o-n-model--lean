module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Pigment

/-! Assemble the signed vector at a fixed depth from the stationary input without replacing the analytic leg by another sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn


open Network Network.Flow
open Slot (Local Mass)
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Acceleration
open Calibration.Symmetry
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r : ℝ} {X Y : Finset Site}
    {η : Wide} {g : Group3}

open Letter.Period.Magnetic.Report (colors colors_apply)
open Acceleration.Menu (Signal)
open Experiment.Price (Natural)
variable {A : Type} [Fintype A] {Δ σ : ℝ} {β : Group3 →* Equiv.Perm A}
    {s : Signal A F u Δ σ} {U : A → Mass F u} {v : Table.Map F.Tone}
    (hn : Natural s β)
    (hu : ∀ g a, Same η (Cube.action g (U (β g a))) (U a))

variable {γ : ℝ} (h : Slot.Room F u η γ) (c : Slot.Placement F u) (o : F.Tables)

include h c o in
theorem spin_leg (he : s.R.leg = h.phi c o) :
    Spins η (fun i => s.R.leg i v) := by
  intro g i
  rw [he]
  have hh := Cube.spin_turn h c (Slot.dimension o η v) g i
  rw [show Cube.push g (h.phi c o i v) = _ from hh]
  exact Same.refl _

include hn in
theorem spin_vector (hc : Compresses η s.R s.R.base)
    (hl : Spins η (fun i => s.R.leg i s.R.base))
    (b : ℕ) (hu : ∀ g a, Same η (Cube.action g (s.input b (β g a))) (s.input b a))
    (j n k : ℕ) : Spins η (s.vector j n b k) := by
  unfold Signal.vector Signal.piece
  apply Spins.scale
  apply Spins.scale
  by_cases hk : k = 0
  · subst k
    simp only [Letter.Period.Magnetic.Report.Replacement.raw]
    exact pigment hn hu
  intro g i
  rw [map_add,smul_add]
  refine Same.add ?_ (spins_rest hn hu hc hk g i)
  simp only [Letter.Period.Magnetic.Report.Replacement.main_apply]
  exact ((hl.scale _).scale _) g i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn
end
