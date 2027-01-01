module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Halo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Edge
import Mathlib.Tactic.Linarith

/-! Outside the inner test radius every inactive query is precisely
one of the retained grades. The initial test determines it pointwise. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)

variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L s.length ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer (Position Station)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}
    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L s.length ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

open Layer (Target Mask selectedPrefix)
open Frontier.Letter.Physical (extract)
open Raw (Evidence)
variable {h e : ℕ} {Q : Ports (L.State B U)}
    {E Y C : Type} {f : L.State B U → Y} {k₀ : Y → E} {f₀ : L.State B U → C}
    {τ : Target L b₀ s h (Trace.window v z) Q}
    {tag : Mask n}

variable {g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ}
    {u₀ w₀ : Query L s.length ℓ (h+1) v R (axis 1 z)}
    {D₀ : Frontier.Layout (Query L s.length ℓ (h+1) v R (axis 1 z))}

def rim (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ) (m₀ : ℕ) (τ : Target L b₀ s h (Trace.window v z) Q) :=
  outer (g₀.mesh (marked τ.mask)).balls (seek τ.mask) (axis 1 z) v (span R (ranks s.length R) m₀)

def first (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ) (m₀ : ℕ)
    (τ : Target L b₀ s h (Trace.window v z) Q) :
    Arena g₀ (marked τ.mask) (g₀.rim m₀ τ) (h+1) :=
  g₀.initial _ _ _ fun _ _ hu => (Nat.succ_ne_zero _ hu.1.symm).elim

theorem held (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (τ : Target L b₀ s h (Trace.window v z) Q)
    (ht : Q.Test (Trace.window e z) (Trace.window v z) f f₀ k₀) (m₀ : ℕ) :
    g₀.Holds (s := s) (marked τ.mask) b₀ (g₀.rim m₀ τ) (h+1)
      (e+2*span R (ranks s.length R) m₀) (.record (k₀ ∘ f)) := by
  rintro ⟨p,hp⟩ _ hn hd
  obtain ⟨hi,hp'⟩ := (not_not.mp (show ¬ ¬ (L.level (source p) = h+1 ∧ marked τ.mask p) from hn))
  have hj := sized hp hi
  change (e:ℝ)+2*span R (ranks s.length R) m₀ <
    dist (axis 1 z) (point L ℓ (h+1) (source p)) + size m ℓ (h+1) (L.level (source p)) at hd
  rw [hi,size_self] at hd
  have hr : 100 ≤ (R:ℝ) := by exact_mod_cast g₀.big
  have he : L.slot (source p) ∉ Trace.window e z := by
    intro he
    have hh := (in_window (ℓ := ℓ) hi).mp he
    linarith only [hd,hh,hr,g₀.budget s.length m₀]
  rcases p with p|⟨u,k⟩
  · exact (Nat.succ_ne_zero _ hi.symm).elim
  have hb : u = τ.top (L.slot (.inr u)) hj :=
    Sum.inr.inj (top_slot τ hi hj)
  have h := marked_adds (j := L.slot (.inr u)) (σ := σ) (τ := τ) (mem_sdiff.mpr ⟨hj,he⟩) ht (r := k) (by
    rw [← hb]
    exact hp')
  rw [← hb] at h
  exact h

theorem top_held
    (τ : Target L b₀ s h (Trace.window v z) Q)
    (ht : Q.Test (Trace.window e z) (Trace.window v z) f f₀ k₀)
    (hi : L.level i = h+1)
    (hj : L.slot i ∈ Trace.window v z) (he : L.slot i ∉ Trace.window e z)
    (x y) (hh : (Evidence.record (k₀ ∘ f)).code x y) :
    extract b₀ x i = extract b₀ y i := by
  have hv := τ.visible y x _ hj (ht.visible _ _ hh _ (mem_sdiff.mpr ⟨hj,he⟩))
  have hc := top_slot τ hi hj
  exact (congrArg (extract b₀ x) hc).trans (hv.1.symm.trans (congrArg (extract b₀ y) hc.symm))

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
