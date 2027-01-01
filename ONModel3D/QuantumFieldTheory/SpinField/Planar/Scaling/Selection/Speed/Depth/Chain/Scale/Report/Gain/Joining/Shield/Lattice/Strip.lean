module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Standing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep active queries inside the visible strip even after expanding
their raw support and going up to the top ancestor. -/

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

theorem windows (he : e ≤ v) : Trace.window e z ⊆ Trace.window v z :=
  fun _ hi => mem_move_box.mpr ((mem_move_box.mp hi).trans (Nat.cast_le.mpr he))

def strip (e : ℕ) (u : Query L n ℓ N v R (axis 1 z)) :=
  (e:ℝ)+5*R < dist (axis 1 z) (point L ℓ N (source u.val)) ∧
    dist (axis 1 z) (point L ℓ N (source u.val)) ≤ (v:ℝ)-5*R

theorem window_bound (τ : Target L b₀ s h (Trace.window v z) Q)
    (j : Site) (hj : j ∈ Trace.window v z) :
    dist (axis 1 z) (point L ℓ (h+1) (.inr (τ.top j hj))) ≤ v :=
  (in_window (i := .inr (τ.top j hj)) rfl).mp hj

theorem distant (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (τ : Target L b₀ s h (Trace.window v z) Q) {m₀ : ℕ}
    (hl : (e:ℝ)+2*span R (ranks s.length R) m₀ <
      dist (axis 1 z) ((g₀.mesh (marked τ.mask)).center u₀))
    (hh : dist (axis 1 z) ((g₀.mesh (marked τ.mask)).center u₀) ≤
      (g₀.rim m₀ τ).outer + (g₀.mesh (marked τ.mask)).radius u₀/30) :
    strip e u₀ := by
  let M := g₀.mesh (marked τ.mask)
  let t := span R (ranks s.length R) m₀
  have hp : M.radius u₀ ≤ t := by
    have h₁ := g₀.payment (marked τ.mask) m₀ u₀ u₀.property.1
    rwa [size_self,mul_one] at h₁
  have hr : 5*R ≤ t := g₀.budget _ _
  change dist (axis 1 z) (M.center u₀) ≤ (v:ℝ)-2*t+M.radius u₀/30 at hh
  change (e:ℝ)+2*t < dist (axis 1 z) (M.center u₀) at hl
  change (e:ℝ)+5*R < dist (axis 1 z) (M.center u₀) ∧ dist (axis 1 z) (M.center u₀) ≤ (v:ℝ)-5*R
  constructor <;> linarith only [hl,hh,hr,hp,Nat.cast_nonneg (α := ℝ) R]

theorem strip.band (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (hs : strip e u₀) (hi : i ∈ forest L (source u₀.val) R) :
    (e:ℝ)+1 < dist (axis 1 z) (point L ℓ (h+1) i) ∧
      dist (axis 1 z) (point L ℓ (h+1) i)+1 ≤ v := by
  have hr : 100 ≤ (R:ℝ) := by exact_mod_cast g₀.big
  have hu := (forest_dist (ℓ := ℓ) (N := h+1) g₀.regular hi).trans_le
    (mul_le_of_le_one_right (by positivity) (g₀.small u₀.property.1))
  constructor
  · linarith only [hr,hs.1,hu,dist_triangle (axis 1 z) (point L ℓ (h+1) i) (point L ℓ (h+1) (source u₀.val)),dist_comm (point L ℓ (h+1) i) (point L ℓ (h+1) (source u₀.val))]
  linarith only [hr,hs.2,hu,dist_triangle (axis 1 z)
    (point L ℓ (h+1) (source u₀.val)) (point L ℓ (h+1) i)]

theorem covered_by (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ)
    (τ : Target L b₀ s h (Trace.window v z) Q) (hi : L.level i ≤ h+1)
    (hx : dist (axis 1 z) (point L ℓ (h+1) i)+1 ≤ v) :
    ∃ j, ∃ hj : j ∈ Trace.window v z, Below L (.inr (τ.top j hj)) i := by
  obtain ⟨k,hk,hb⟩ := g₀.above le_rfl hi (by
    unfold reach
    linarith only [hx,Nat.cast_nonneg (α := ℝ) R])
  have hh := below_near (ℓ := ℓ) (N := h+1) g₀.regular hb
  rw [hk,size_self,dist_comm] at hh
  have hv : L.slot k ∈ Trace.window v z := (in_window (ℓ := ℓ) hk).mpr (by
    linarith only [hx,hh,dist_triangle (axis 1 z) (point L ℓ (h+1) i) (point L ℓ (h+1) k)])
  exact ⟨_,hv,(top_slot τ hk hv) ▸ hb⟩

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
