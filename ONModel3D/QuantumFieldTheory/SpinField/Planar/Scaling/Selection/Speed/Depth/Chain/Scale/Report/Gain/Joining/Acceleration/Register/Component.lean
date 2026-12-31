module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! An exact reversible partition of all packets into their occupied
parent components. Combining separated components neither creates
fine conflicts nor changes which singletons are replaced. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

open Translation.Vacuum (Pack cover pieces blocks apart_touch touch_apart decompose)

structure Components (m : ℕ) (H : ℝ) (C : Finset (Finset (Finset Site))) : Prop where
  cluster : ∀ D ∈ C, Cluster m H D
  separated : ∀ D ∈ C, ∀ E ∈ C, D ≠ E → (lattice H).Apart (output m D) (output m E)

variable {C C' : Finset (Finset (Finset Site))}

theorem mem_cover : X ∈ cover C ↔ ∃ E ∈ C, X ∈ E := by simp [cover]

theorem Packet.decompose (hD : Packet H D) (g : Geometry m H r u δ) :
    ∃ C, Components m H C ∧ cover C = D := by
  obtain ⟨C,hc,he⟩ := Translation.Vacuum.decompose (second m H) D
  refine ⟨C,⟨fun E hE => ?_,fun A hA B hB h => ?_⟩,he⟩
  · obtain ⟨h₁,h₂⟩ := hc.piece hE
    exact (hD.mono h₁).cluster g.one g.fits h₂
  intro i hi j hj hij
  obtain ⟨X,hX,hx⟩ := mem_output.mp hi
  obtain ⟨Y,hY,hy⟩ := mem_output.mp hj
  exact hc.apart hA hB h X hX Y hY (.inr (fun hh => hh i hx j hy hij))

theorem Components.pack (h : Components m H C) : Pack (second m H) (cover C) C := by
  refine (blocks _).mem_families.mpr ⟨fun D hD => mem_filter.mpr
    ⟨mem_powerset.mpr (fun _ hx => mem_cover.mpr ⟨D,hD,hx⟩),(h.cluster _ hD).connected⟩,?_⟩
  intro D hD E hE he
  by_contra hn
  have ha : (second m H).Apart D E := by
    intro X hX Y hY hh
    have hi := (h.separated D hD E hE hn).restrict (subset_output _ hX) (subset_output _ hY)
    rcases hh with rfl|hc
    · obtain ⟨x,hx⟩ := title_nonempty m ((h.cluster _ hD).1.connected X hX).1
      exact hi x hx x hx ((lattice H).self x)
    exact hc hi
  exact he.elim hn (fun h => h ha)

theorem Components.unique (h : Components m H C) (h' : Components m H C')
    (he : cover C = cover C') : C = C' := by
  have hp := h.pack
  rw [he] at hp
  exact Subset.antisymm (hp.included h'.pack he) (h'.pack.included hp he.symm)

theorem Components.packet (h : Components m H C) (g : Geometry m H r u δ) :
    Packet H (cover C) := by
  constructor
  · intro X hX
    obtain ⟨D,hD,hx⟩ := mem_cover.mp hX
    exact (h.cluster _ hD).1.connected X hx
  intro X hX Y hY he x hx y hy
  obtain ⟨D,hD,hX⟩ := mem_cover.mp hX
  obtain ⟨E,hE,hY⟩ := mem_cover.mp hY
  rcases eq_or_ne D E with rfl|hn
  · exact (h.cluster _ hD).1.apart X hX Y hY he x hx y hy
  exact distinct g (h.cluster _ hD).1 (h.cluster _ hE).1 (h.separated D hD E hE hn) hX hY hx hy

theorem Components.alone (h : Components m H C) (g : Geometry m H r u δ)
    (hD : D ∈ C) (hX : X ∈ D) : Alone m H (cover C) X ↔ Alone m H D X := by
  refine ⟨fun he Y hY => he Y (mem_cover.mpr ⟨D,hD,hY⟩),?_⟩
  intro he Y hY hn x hx y hy
  obtain ⟨E,hE,hY⟩ := mem_cover.mp hY
  rcases eq_or_ne D E with rfl|hh
  · exact he _ hY hn _ hx _ hy
  exact apart g (h.cluster _ hD).1 (h.cluster _ hE).1 (h.separated D hD E hE hh) hX hY hx hy

theorem Components.isolated (h : Components m H C) (g : Geometry m H r u δ)
    (hD : D ∈ C) (hX : X ∈ D) : Isolated m H (cover C) X ↔ Isolated m H D X :=
  and_congr_right' (h.alone g hD hX)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
