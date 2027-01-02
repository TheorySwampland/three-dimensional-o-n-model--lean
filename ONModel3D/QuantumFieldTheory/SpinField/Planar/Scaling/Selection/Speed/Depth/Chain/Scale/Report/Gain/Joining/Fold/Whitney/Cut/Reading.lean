module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Cut.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Cut.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Room
import Mathlib.Tactic.Positivity

/-! Change the base of an entire unweighted graph. The two physical realizations need only furnish separate inverse certificates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate

open Filter Finset Real WordJet PowerSeries
open Meet.Graph (Entries)
open Cut.Wall (feeAt fee_ge_one cost)
open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready Suitable Margin)
open Contact (Words Initial Controlled Valid Realization fill wall form code)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {L j k : ℕ} {H K M ε δ c K' : ℝ} {p : Read.Budget k}
    {r r' : Realization b t} {f g : Words t → Direction}
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F₀ : ℕ → ℕ → List Signal.Mark → X → Direction}
    {R : ℕ → F.Tone → ℝ} {x x' : X}
    {w P : ℕ → ℝ} {d : ℕ → X} {N : ℕ → ℕ} {l : Filter ℕ}
    {s D : ℕ} {C₀ C₁ V σ α : ℝ}

local notation "P₀" => Contact.probe b F₀
local notation "G" => Short.read b.unit b.base b.left b.right F₀

theorem graded (hp : ∀ s j w, Arm.Graded (F₀ s j w)) (b : Book κ) (s j : ℕ) (t : F.Tone) :
    Arm.Graded (Short.read b.unit b.base b.left b.right F₀ s j t) :=
  Cut.Program.finish_graded (Short.graded_slot b.unit b.base b.left b.right hp s j t)
    (code b t)

set_option maxHeartbeats 1400000 in
theorem read (hp : ∀ s j w, Arm.Graded (F₀ s j w))
    (hs : Fits p κ L H K M) (hK : 1 ≤ K) (hM : 0 ≤ M)
    (hw : (b.scheme (form t)).Bounded L H) (hK' : 1 ≤ K')
    (hd : 0 ≤ δ) (hfee : δ*feeAt κ L H K ≤ 1)
    (hi : Initial b t ε j r (P₀ s j t x) K δ)
    (hi' : Initial b t ε j r' (P₀ (s+1) j t x') K δ)
    (hf : Controlled t ε j k (P₀ s j t x) K M)
    (hg : Controlled t ε j k (P₀ (s+1) j t x') K M)
    (he : ∀ w, Ready ε t j w →
      |Read.value k p.t (P₀ s j t x w)-Read.value k p.t (P₀ (s+1) j t x' w)| ≤ p.E*K'^(w.card+1))
    (hv : Valid b t ε j)
    (hh : (code b t).Paid (F.size t) (3*limit κ L H K K') V) :
    |WordJet.read k (G s j t (p.t • x)) - WordJet.read k (G (s+1) j t (p.t • x'))| ≤
      3*p.E*exp (V*F.size t) := by
  rw [← Read.shifted (graded hp b s j t),← Read.shifted (graded hp b (s+1) j t)]
  unfold Short.read Contact.read
  rw [Contact.fill_eq,Contact.fill_eq]
  exact finish hh (limit_one ..) (fun i z hz =>
    slot hs hK hM hw hK' hd hfee hi hi' hf hg he z (hv i z hz))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Gate
end
