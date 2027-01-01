module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Pocket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Pit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Inside
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! The shell and the first contact layer have a common expansion at every depth and insertion point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Insertion.Tree.Route (exterior upper_physical lower_physical)
open Insertion.Tree (Context)
variable {n : ℕ} {a : Fin w.1} (hc : Cut F.protect F.ratio.val w g n a) (he : F.ends = b.ends)
local notation "S" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "R₁" => Template.read L H
local notation "Z" => root b L H D y D₁ (F := F)
local notation "C" => clamp F (Book.entry D)

open Insertion.Tree.Route (base_printed)
variable {q : Sphere} {Z₀ : Family → J} {A₀ : (Fin F.ends.count × Fin F.ends.count) → J}
local notation "N₀" => unmark F.ratio.val F.ratio.property

open Joint.Density.Annulus (stem)
variable (hp : Slot.Placement F (1/3)) (hz : b.Printed L D F Z₀)
    (K : Point 2 → Space J →ₗ[J] J)
    {N : Tuning κ} (hn : Margins F N) (h : ClearAt F w q)
    (r : Expansion F q (clamp F (Book.entry D)) Z₀ w)
local notation "I" => field b L D D₁ K F
local notation "C₀" => Joint.Density.Annulus.close

omit [Fintype κ] in
theorem inside_pit {w : Family} {c : Fin 2} {l : ℕ} {y : Point 2}
    (hy : y ∈ C₀ F N (w,q,c) l) : radius (y-q.1) < q.2.val :=
  hy.2.trans_le ((mul_le_of_le_one_right (pit_pos F N q).le
    (inv_le_one_of_one_le₀ (one_le_pow₀ F.ratio_ge))).trans (pit_le F N q))

include hf he hp hz hn h

theorem husk_read (c : Fin 2) (n : ℕ) :
    Z₀ (F.husk N ((w,q,c),n)) =
      ∑ i, r.weight i * Z₀ (F.husk N ((r.part i,q,c),n)) := by
  simp only [hn.husk_eq]
  exact read_piece b L D hf he hp hz r (husk_piece hf hn h.power c n)

theorem husk_field (c : Fin 2) (n : ℕ) (hy : radius (y-q.1) < q.2.val) :
    I (F.husk N ((w,q,c),n)) y =
      ∑ i, r.weight i * I (F.husk N ((r.part i,q,c),n)) y := by
  simp only [hn.husk_eq]
  exact field_piece b L D y D₁ hf he hp hz K r (husk_piece hf hn h.power c n) hy

theorem stem_read (c : Fin 2) (n : ℕ) (u : J) (k : κ) :
    stem F N Z₀ u (w,q,c) n k =
      ∑ i, r.weight i * stem F N Z₀ u (r.part i,q,c) n k := by
  have hg (j : Fin F.ends.count) :
      Z₀ (F.stem N j ((w,q,c),n)) =
        ∑ i, r.weight i * Z₀ (F.stem N j ((r.part i,q,c),n)) := by
    simp only [Network.Flow.Frame.stem,hn.core_eq]
    exact read_piece b L D hf he hp hz r (stem_piece hf hp h.power j n)
  simp only [stem,hg,smul_sum,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_smul_comm,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
