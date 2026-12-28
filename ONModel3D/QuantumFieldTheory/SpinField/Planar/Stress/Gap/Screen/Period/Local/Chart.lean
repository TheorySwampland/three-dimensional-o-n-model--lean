module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutCount

/-!
# Reading a lattice observable in a translated chart
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local


open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian

open Construction Construction.WallGate
open Critical.Cut (box_subset)
open Construction.Displacement (add_mem step_mem)

variable {V E : Type} {u v : E → V} {φ ψ : Site → V} {N M r s : ℕ}
  {x y : Site} {X Y : Observable}

/-- Read an observable on the full spin configuration pulled back by the chart. -/
def read (φ : Site → V) (F : Observable) (σ : V → Circle) : ℝ :=
  F (fun x => XY.point.symm (σ (φ x)))

theorem continuous_read (φ : Site → V) (hX : Continuous X) :
    Continuous (read φ X) :=
  hX.comp (continuous_pi fun x => XY.point.symm.continuous.comp (continuous_apply (φ x)))

theorem read_agree {D : Finset Site} (hX : DependsOn X (D : Set Site)) (σ τ : V → Circle)
    (he : ∀ x ∈ D, σ (φ x) = τ (φ x)) : read φ X σ = read φ X τ :=
  hX fun x hx => congrArg XY.point.symm (he x hx)

theorem read_sample {D : Finset Site} (hX : DependsOn X (D : Set Site)) (σ : V → Circle) :
    read φ X σ = sample D X (fun i => σ (φ i.val)) := by
  apply hX
  intro x hx
  rw [fillRegion, dite_eq_left (show x ∈ D from hx)]
  rfl

namespace Chart

theorem mono (h : Chart u v φ N) (hr : r ≤ N) : Chart u v φ r where
  inj := h.inj.mono (Finset.coe_subset.mpr (box_subset (Nat.add_le_add_right hr 1)))
  edge z hz := h.edge z (box_subset hr hz)
  outgoing z hz := h.outgoing z (box_subset hr hz)
  incoming z hz := h.incoming z (box_subset hr hz)

private theorem shifted (hx : x ∈ box M) (hr : M+r ≤ N) {z : Site} (hz : z ∈ box r) :
    x+z ∈ box N :=
  box_subset hr (add_mem hx hz)

private theorem shift_inj (h : Chart u v φ N) (hx : x ∈ box M) (hr : M+r ≤ N) :
    Set.InjOn (fun y => φ (x+y)) (↑(box (r+1)) : Set Site) := by
  intro a ha b hb he
  have hm : M+(r+1) ≤ N+1 := by omega
  have ha' := shifted hx hm (show a ∈ box (r+1) from ha)
  have hb' := shifted hx hm (show b ∈ box (r+1) from hb)
  have hz : x+a = x+b := h.inj ha' hb' he
  exact add_left_cancel hz

private theorem shift_edge (h : Chart u v φ N) {z : Site} (h₀ : x+z ∈ box N) (i : Fin 3) :
    ∃! e : E, u e = φ (x+z) ∧ v e = φ (x+(z+Pi.single i 1)) := by
  have hi := h.edge (x+z) h₀ i
  rw [add_assoc x z] at hi
  exact hi

private theorem shift_out (h : Chart u v φ N) {z : Site} (h₀ : x+z ∈ box N)
    (e : E) (he : u e = φ (x+z)) : ∃ i : Fin 3, v e = φ (x+(z+Pi.single i 1)) := by
  obtain ⟨i,hi⟩ := h.outgoing (x+z) h₀ e he
  exact ⟨i,hi.trans (congrArg φ (add_assoc x z _))⟩

private theorem shift_in (h : Chart u v φ N) {z : Site} (h₀ : x+z ∈ box N)
    (e : E) (he : v e = φ (x+z)) : ∃ i : Fin 3, u e = φ (x+(z-Pi.single i 1)) := by
  obtain ⟨i,hi⟩ := h.incoming (x+z) h₀ e he
  exact ⟨i,hi.trans (congrArg φ (add_sub_assoc x z _))⟩

theorem shift (h : Chart u v φ N) (hx : x ∈ box M) (hr : M+r ≤ N) :
    Chart u v (fun y => φ (x+y)) r where
  inj := shift_inj h hx hr
  edge _z hz := shift_edge h (shifted hx hr hz)
  outgoing _z hz := shift_out h (shifted hx hr hz)
  incoming _z hz := shift_in h (shifted hx hr hz)

/-- The chart viewed as an embedding of its prescribed cube. -/
def embed (h : Chart u v φ N) : ↥(box N) ↪ V :=
  ⟨fun z => φ z.val, fun a b he => Subtype.ext (h.inj
    (box_subset (Nat.le_succ N) a.property) (box_subset (Nat.le_succ N) b.property) he)⟩

@[simp] theorem embed_apply (h : Chart u v φ N) (z : ↥(box N)) :
    h.embed z = φ z.val := rfl

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local
end
