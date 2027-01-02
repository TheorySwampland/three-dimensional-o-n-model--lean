module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Children
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Charge

/-! Sum the translates in a prescribed set of centers without changing the radius of the common reading word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread

open Finset Reference
open WordJet (Direction)
open PowerSeries (coeff coeff_mk)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine grid)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside crop block_place table_crop add_inside neg_inside)
open Actual.Update.Ring (combine_add moment_iff)
open Potential.Posterior (Envelope norm_sum)
open Potential.Cell (value block)
open Actual.Jet (Fields Laws point)
open scoped Classical

variable {A X : Type} {w r n m M N : ℕ}

def packet (h : w+r ≤ N) (g : Word A r → Direction) (x : Word A N) : Direction :=
  ∑ c : ↥(box w), g (crop (move_inside c.property h) x)

theorem packet_sub (h : w+r ≤ N) (f g : Word A r → Direction) :
    packet h f - packet h g = packet h (f-g) := by
  funext x
  simp only [Pi.sub_apply,packet,sum_sub_distrib]

theorem packet_lift (h : w+r ≤ n) (h' : n ≤ N) (g : Word A r → Direction) :
    Potential.Posterior.crop h' (packet h g) = packet (h.trans h') g := by
  rfl

theorem lift_packet (h : w+n ≤ N) (h' : r ≤ n) (g : Word A r → Direction) :
    packet h (Potential.Posterior.crop h' g) = packet ((Nat.add_le_add_left h' w).trans h) g := by
  rfl

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → ℕ → Letters A} {κ : ℝ}
    (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (V : Fields X q)
    (s : ℕ) (x : X) (i : ℕ)

theorem packet_block (h : M+M ≤ N) :
    packet (combine_add m h) (value hκ hq V s x i M) =
      ∑ u : ↥(box M), Potential.Cell.block hκ hq V s x i m M ∘
        crop (block_place (move_inside u.property h) m) := by
  funext y
  rw [packet,← Equiv.sum_comp (grid M m),Fintype.sum_prod_type,Finset.sum_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [Function.comp_apply,Lag.children]
  refine sum_congr rfl fun d _ => ?_
  unfold Lag.child
  refine congrArg (value hκ hq V s x i M) ?_
  funext j
  refine congrArg y (Subtype.ext ?_)
  exact add_assoc (width m • u.val) d.val j.val

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Spread
end
