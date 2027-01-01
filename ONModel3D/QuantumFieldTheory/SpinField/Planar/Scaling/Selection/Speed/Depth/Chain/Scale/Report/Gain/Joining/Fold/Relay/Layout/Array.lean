module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Context
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Point
import Mathlib.Tactic.Linarith

/-! A word at a selected level is read by the same independent product
of annular kernels as a graph word. The points here are actual lattice
translations of a single unshifted template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout

open Critical Reference Network TreeJet
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Stress.Insertion.Radial (Word)
open Magnetic.Word.Geometry (Spaced)
open QFTInfra.Foundation (Point radius)
open scoped Classical

def array (m N j : ℕ) (p : Site) (ρ τ r : Spacing) (w : Word) (x : Fin w.length → Point 2)
    (l : Fin w.length) :=
  TreeJet.Layout.sensor m N ρ j (mark p τ r (x l) (w.label l))

variable {A κ : Type} [Fintype A] {m N j B n i : ℕ} {R ρ τ r : Spacing} {ε : ℝ}
    {K : Channel (width m) A} {F : Flow.Frame κ} {b : Book κ} {p : Site} {D : Set Site}

theorem Zone.family (h : Zone m N j p R ρ τ r) (hc : Meet.Mixing.Interior K)
    (hs : 64*ρ.val ≤ ε) (w : Word) (x : Fin w.length → Point 2)
    (hx : Spaced ε x) (hr : ∀ l, radius (x l) ≤ 4)
    (hd : ∀ l, ↑(field m N j p ρ τ r (x l)) ⊆ D) :
    Entry.Family K j (Entry.cost N j) (domain m j) D (array m N j p ρ τ r w x) := by
  have hu (l) := (h.foot (hr l)).sensor hc
  refine ⟨fun l => (hu l).mono (hd l) le_rfl,?_⟩
  intro l k hlk
  have hv : 4*ρ.val < radius (x l-x k) := by
    have he := (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 64 by norm_num) ρ.property.le).trans hs
    exact lt_of_le_of_lt (show 4*ρ.val ≤ ε+ε by linarith only [he]) (hx l k hlk)
  exact (h.apart hv).mono (fun _ hz => (hu l).localize hz) (fun _ hz => (hu k).localize hz)

namespace Context

variable (h : Context K N j B n p R ρ F b ε r) (hi : i ≤ n)

local notation "a" => level F.ratio r i
local notation "U" => TreeJet.Layout.inner m (j^N) (height R a) p
local notation "V" => TreeJet.Layout.outer m (j^N) (height R a) p

include h hi

theorem front (z : κ) (w : (b.inner z).support) :
    Entry.Family K j (Entry.cost N j) (domain m j) ↑U
      (array m N j p ρ b.unit a w.val.val w.val.val.point) := by
  have he := h.plan.zone i hi
  have hl (k) := (w.val.property k).2.le.trans h.small
  exact he.family h.interior h.spread _ _ (h.margin.inner z w)
    (fun k => (hl k).trans (by linarith only [he.small]))
    (fun k => Finset.coe_subset.mpr (he.inside (hl k)))

theorem rear (z : κ) (w : (b.outer z).support) :
    Entry.Family K j (Entry.cost N j) (domain m j) (V : Set Site)ᶜ
      (array m N j p ρ b.unit a w.val.val w.val.val.outer) := by
  have he := h.plan.zone i hi
  refine he.family h.interior h.spread _ _ (h.margin.outer z w)
    (fun k => (Flow.Pattern.inverted_high w.val k).2.le) ?_
  exact fun k _ hx hy => Finset.disjoint_left.mp (he.outside (w.val.val.outside k)) hx hy

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout
