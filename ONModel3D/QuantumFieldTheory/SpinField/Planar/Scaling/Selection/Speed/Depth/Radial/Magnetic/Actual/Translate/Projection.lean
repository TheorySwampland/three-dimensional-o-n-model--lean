module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate.Crop
import Mathlib.Tactic.Positivity

/-! At degree zero a single complete separating ring suffices.
There is no loss from the number of energy insertion positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract group le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open StatisticalMechanics (mem_move)
open Actual.Update
open Actual.Update.Ring
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A U Z : Type} {m N n s l r a d k : ℕ} {u v : Site}
    {h : τ u (box s) ⊆ box N}
    {b : Word A m × U → Z} {P : Precision}
    {H : Layers A} {R : Finset (Fin (d+1))}

theorem zero_cut {X : Type} [Fintype X] (p : Law X) (P : Precision) (k : ℕ) :
    Fibre.Cut P p k 0 0 := by
  refine ⟨fun _ => ?_,Moment.uniform p k (P.err_nonneg _) (fun _ => ?_)⟩
  · rw [Pi.zero_apply,abs_zero]
    exact (P.pow_pos _).le
  rw [sub_self,abs_zero]
  exact P.err_nonneg _

variable [Fintype A] [Fintype U]
    {p : Law (Word (Word A m × U) N)}
    {q : Law (Word (Word A m × U) s)}
    {g G : Word (Word A m × U) s → ℝ}

theorem projection (hp : Fibre.Budget P 0) (hk : 0 < k)
    (h : s ≤ N) (hu : Image p q (extract h))
    (hs : Shield p b a (box_subset h) (P.E^(2^0*k)))
    (hg : Fibre.Cut P q (Fibre.order 0 k) G g)
    (hr : ReadsOn (fun i : ↥(box N) => i.val ∈ box a) (g ∘ extract h)) :
    Moment p k (P.err (Fibre.exponent 0+5))
      (fun x => Fibre.response p (terminal b) 0 0 (G ∘ extract h) x -
        Fibre.response q (terminal b) 0 0 G (extract h x)) := by
  have ht := terminal_sees b h
  have hg' : Fibre.Cut P p (Fibre.order 0 k) (G ∘ extract h) (g ∘ extract h) :=
    ⟨fun x => hg.uniform _,(hu.moment _).mpr hg.error⟩
  have h₁ := hp.cut hk (terminal b) (zero_cut p _ _) hg'
  have h₂ := hp.inner hk hs le_rfl hu ht (inner_sees b h le_rfl) (a := 0)
    (by intro y; rw [Pi.zero_apply,abs_zero]; exact (P.pow_pos _).le)
    (fun _ _ _ => rfl) (fun y => (hg.uniform y).trans (P.pow_mono (by decide))) hr
  have h₃ := hp.cut hk (terminal b) (zero_cut q _ _) hg
  exact ((h₁.chain h₂ hk).chain ((hu.moment _).mpr h₃.reverse) hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Translate
end
