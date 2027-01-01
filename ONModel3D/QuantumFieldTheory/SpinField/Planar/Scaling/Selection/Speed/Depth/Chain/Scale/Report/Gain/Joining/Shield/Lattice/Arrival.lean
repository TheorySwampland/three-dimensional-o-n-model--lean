module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Strip
import Mathlib.Tactic.Linarith

/-! Every visit made by the initial march is admissible. The local
prefix retains all prescribed grades of every affected top mother
and leaves the center and exterior unchanged. -/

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

open Layer (rangeTo mem_rangeTo)
open Layer.Spot (Visit Schedule)

theorem equal_group (hj : j ∈ forest L i R) (hi : L.level i ≤ L.level j) :
    j ∈ group L i R := by
  obtain ⟨k,hk,h⟩ := mem_forest.mp hj
  have he := h.descends.same (le_antisymm ((mem_group.mp hk).1.le.trans hi) h.descends.bound)
  exact he ▸ hk

theorem preserves (τ : Target L b₀ s h (Trace.window v z) Q)
    (hu : seek τ.mask u₀) {j : Site} (hj : j ∈ Trace.window v z)
    (he : Sum.inr (τ.top j hj) ∈ forest L (source u₀.val) R)
    (x y : L.State B U)
    (hx : ((g₀.dossier d (marked τ.mask) u₀).known σ b₀ s).code x y) :
    selectedPrefix b₀ s τ.mask (τ.top j hj) x y := by
  have hh := equal_group he u₀.property.1
  have h₀ : L.level (source u₀.val) = h+1 := (mem_group.mp hh).1.symm
  have hn : ¬ marked τ.mask u₀.val := fun hm => hu ⟨h₀,hm⟩
  refine ⟨congrFun hx.1 ⟨_,hh⟩,fun i hi => ?_⟩
  have hp : 0 < L.level (source u₀.val) := by rw [h₀]; omega
  have ht := marked_before (R := R) (w := τ.top j hj) hp hi hn
  exact (hx.2 (.inr (τ.top j hj,some i)) (mem_filter.mpr ⟨mem_univ _,hh,ht⟩)).symm

theorem strip.covers (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (τ : Target L b₀ s h (Trace.window v z) Q) (hs : strip e u₀) :
    τ.covers (forest L (source u₀.val) R) :=
  fun _ hi => g₀.covered_by τ ((forest_level hi).trans u₀.property.1) (hs.band g₀ hi).2

theorem strip.excludes (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (τ : Target L b₀ s h (Trace.window v z) Q) (hs : strip e u₀)
    (he : e ≤ v) (j : Site) (hj : j ∈ Trace.window e z)
    (i : L.Index) (hb : Below L (.inr (τ.top j (windows he hj))) i) :
    i ∉ forest L (source u₀.val) R := by
  intro hi
  let k : L.Index := Sum.inr (τ.top j (windows he hj))
  have hj' : dist (axis 1 z) (point L ℓ (h+1) k) ≤ e :=
    (in_window (i := k) rfl).mp hj
  have hh := below_near (ℓ := ℓ) (N := h+1) g₀.regular hb
  change dist (point L ℓ (h+1) k) _ < size m ℓ (h+1) (h+1)/2 at hh
  rw [size_self] at hh
  linarith only [hj',hh,(hs.band g₀ hi).1,
    dist_triangle (axis 1 z) (point L ℓ (h+1) k) (point L ℓ (h+1) i)]

theorem held_at (τ : Target L b₀ s h (Trace.window v z) Q)
    (ht : Q.Test (Trace.window e z) (Trace.window v z) f f₀ k₀)
    (w : Query L s.length ℓ (h+1) v R (axis 1 z))
    (hn : ¬ seek τ.mask w) (he : L.slot (source w.val) ∉ Trace.window e z) :
    (Issue.one σ b₀ s w.val).Adds (.record (k₀ ∘ f)) := by
  obtain ⟨hi,hp⟩ := not_not.mp (show ¬ ¬ (L.level (source w.val) = h+1 ∧ marked τ.mask w.val) from hn)
  have hj := sized w.property hi
  rcases w with ⟨p|⟨u,k⟩,h⟩
  · exact (Nat.succ_ne_zero _ hi.symm).elim
  have hb : u = τ.top (L.slot (.inr u)) hj := Sum.inr.inj (top_slot τ hi hj)
  have hh := marked_adds (j := L.slot (.inr u)) (σ := σ) (τ := τ)
    (mem_sdiff.mpr ⟨hj,he⟩) ht (r := k) (by rw [← hb]; exact hp)
  rw [← hb] at hh
  exact hh

theorem arrive (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (τ : Target L b₀ s h (Trace.window v z) Q) (he : e ≤ v) (m₀ d : ℕ)
    (ho : g₀.Order (marked τ.mask) D₀)
    (ht : Q.Test (Trace.window e z) (Trace.window v z) f f₀ k₀) :
    Schedule (g₀.dossier d (marked τ.mask)) σ b₀ (g₀.rim m₀ τ) D₀
      (e+2*span R (ranks s.length R) m₀) (.record f) (.record (k₀ ∘ f)) := by
  refine schedule (g₀.first m₀ τ) ho ?_
  intro u hu hl hh
  have hs : strip e u := g₀.distant τ hl hh
  refine ⟨τ.access ht (hs.covers g₀ τ) (g₀.fits u) (windows he)
    (hs.excludes g₀ τ he) (fun _ hj hm => preserves τ hu hj hm),?_,?_⟩
  · intro j hj ha
    have h := hs.band g₀ (forest_contains _ _ _ hj)
    have hv := (in_window (ℓ := ℓ) ha (v := v) (z := z)).mpr
      (by linarith only [h.2])
    exact top_held τ ht ha hv (fun ht => by
      linarith only [h.1,(in_window (ℓ := ℓ) ha).mp ht])
  intro w hw ha hn
  have htop : L.level (source w.val) = h+1 := (not_not.mp (show ¬ seek τ.mask w from hn)).1

  have hR : 100 ≤ (R:ℝ) := by exact_mod_cast g₀.big
  have hp := (g₀.small u.property.1)
  have hh := hw.2
  change dist (point L ℓ (h+1) (source u.val)) (point L ℓ (h+1) (source w.val)) ≤
    R*size m ℓ (h+1) (L.level (source u.val)) + size m ℓ (h+1) (L.level (source w.val)) at hh
  rw [htop,size_self] at hh
  have hj : L.slot (source w.val) ∉ Trace.window e z := by
    intro hj
    have hf := (in_window (ℓ := ℓ) htop).mp hj
    rw [dist_comm] at hh
    linarith only [hf,hs.1,hh,hR,mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) R) hp,
      dist_triangle (axis 1 z) (point L ℓ (h+1) (source w.val)) (point L ℓ (h+1) (source u.val))]
  exact held_at τ ht w hn hj

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
