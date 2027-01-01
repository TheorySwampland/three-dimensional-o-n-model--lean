module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Monomial

/-! A signed relabeling of the two colors acts on a magnetic product by the sign of that very word. The spatial permutation acts on the original lattice positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Reference
open Selection.Network Selection.Network.Flow
open QFTInfra.Foundation (Point)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3 Space Signed site site_box point point_linear digit bits)
open Stress.Fixed.Construction.Mesh.Root (nearest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Acceleration.Menu (node rounded picked)
open Selection.Network.Flow.Slot (scale)
open scoped Classical

namespace Price

variable {κ : Type} {F : Frame κ} {m j : ℕ} {r s : ℝ} {x : Point 2}

open Selection.Speed.Depth.Radial.Magnetic.Word.Cut.Free (functional functional_finset)
open Acceleration.Menu (Signal fold)
open Selection.Letter.Packet.Field.Annulus.Symmetry (factor)
open Carrier.Spin (carryWord)

variable {A : Type} [Fintype A] {u Δ σ : ℝ} {n b k : ℕ}
    (q : Signal A F u Δ σ) {β : Group3 →* Equiv.Perm A}

def Natural (β : Group3 →* Equiv.Perm A) :=
  ∀ (g : Group3) j a, q.mark j ((β g).symm a) =
    g.2.sign j * q.mark (g.2.perm j) a

theorem natural (q : Signal (A × Recovery.Letter.Tag.Bits) F u Δ σ)
    (h : q.mark = Recovery.Letter.Tag.mark) (ρ : Group3 →* Equiv.Perm A) :
    Natural q (bits ρ) := by
  intro g j a
  rw [h]
  exact Recovery.Letter.Restart.Symmetry.mark (ρ g) g.2 j a

variable {q}

theorem turn_weight (ht : Natural q β) (g : Group3) (p : Flow.Pattern)
    (hp : ∀ i, Clear ((width m:ℝ) • (((scale F j).val/r) • p.point i)))
    (w : Word A m) :
    q.weight r m j n b k p ((carryWord β g m).symm w) =
      factor g.2 p.color * q.weight r m j n b k (Mark.Group.pattern g p) w := by
  unfold Signal.weight factor
  change _ = (∏ i : Fin p.size, g.2.sign (p.color i)) *
    ∏ a : Fin p.size, q.scalar j n b k (g.2.perm (p.color a))
      (w (picked r (scale F j).val m (point g.1 (p.point a))))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  change q.scalar j n b k (p.color i)
    ((β g).symm (w (digit g.1 m (picked r (scale F j).val m (p.point i))))) =
      _ * q.scalar j n b k (g.2.perm (p.color i))
        (w (picked r (scale F j).val m (point g.1 (p.point i))))
  rw [picked_turn g.1 (hp i),Signal.scalar,Signal.scalar,ht]
  exact mul_left_comm _ _ _

theorem turn_read (ht : Natural q β) (g : Group3) (p : Flow.Pattern)
    (hp : ∀ i, Clear ((width m:ℝ) • (((scale F j).val/r) • p.point i)))
    (w : Word A m) :
    read q r m j n b k w (Mark.Group.action ℝ g (Mark.word ℝ (p.at F.ends.unit Frame.unit))) =
      read q r m j n b k ((carryWord β g m).symm w) (Mark.word ℝ (p.at F.ends.unit Frame.unit)) := by
  rw [Mark.Group.action_pattern,map_smul,pattern,pattern,turn_weight ht g p hp w]
  rfl

end Price
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
