module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Sleeve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Restricted
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Range
import Mathlib.Tactic.Linarith

/-! Use the exact chart at or below the observed generation. Higher
rows lie outside the final cut and are eliminated from the
posterior by the early exterior condition. -/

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

open Layer (Sewn Position)
open Layer.Spot (Restricted)
open Layer.Delete (Knows shrink)
open History (Disclosure)

variable {hs₀ : Sweep.State (Query L s.length ℓ (h+1) v R (axis 1 z))}

def beyond (o : Space) (r : ℝ) : Space := fun i => o i + (|r|+1)

theorem beyond_dist (o : Space) (r : ℝ) : r < dist o (beyond o r) := by
  refine lt_of_lt_of_le ?_ (dist_le_pi_dist o (beyond o r) 0)
  rw [Real.dist_eq,beyond,sub_add_eq_sub_sub,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)]
  linarith only [le_abs_self r]

def cutoff (L : Layout m) (ℓ N : ℕ) (o : Space) (r : ℝ) (i : L.Index) :=
  if L.level i ≤ N then point L ℓ N i else beyond o r

theorem retained (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ) (d : ℕ)
    (τ : Target L b₀ s h (Trace.window v z) Q) (u : Query L s.length ℓ (h+1) v R (axis 1 z)) :
    source (g₀.dossier d (marked τ.mask) u).home ∈ rangeTo L (h+1) := mem_rangeTo.mpr u.property.1

def startPos (g₀ : Scene L ℓ (h+1) v R (axis 1 z) σ) (d m₀ : ℕ)
    (τ : Target L b₀ s h (Trace.window v z) Q) :=
  let Z := g₀.rim m₀ τ
  let M := station σ b₀ s (g₀.dossier d (marked τ.mask))
  (g₀.first m₀ τ).position (Layer.Delete.station M (g₀.retained d τ)) (fun _ => rfl)
    (cutoff L ℓ (h+1) Z.z Z.outer) (fun _ he => ite_eq_left he)

theorem start_cell (hi : L.level i ≤ h+1) :
    (g₀.startPos d m₀ τ).cell i = point L ℓ (h+1) i := ite_eq_left hi

theorem start_off (h₁ : i ∈ (g₀.startPos d m₀ τ).atoms hs₀) : L.level i ≤ h+1 := by
  by_contra hh
  let Z := g₀.rim m₀ τ
  have ht : dist Z.z (cutoff L ℓ (h+1) Z.z Z.outer i) < Z.outer :=
    ((g₀.startPos d m₀ τ).cell_mem.mp h₁).1
  rw [cutoff,ite_eq_right hh] at ht
  exact (beyond_dist _ _).not_ge ht.le

theorem start_cut (he : e ≤ v)
    (hi : ∀ p, dist (g₀.rim m₀ τ).z p ≤ e+2*span R (ranks s.length R) m₀ →
      Inside (g₀.rim m₀ τ) hs₀ p) :
    let M := g₀.startPos d m₀ τ
    Sewn (shrink (Layer.Sensor.board σ b₀) (rangeTo L (h+1))) Q (Trace.window e z)
      (Trace.window v z) (M.raw hs₀) (M.atoms hs₀) := by
  let M := g₀.startPos d m₀ τ
  have hr : 1 ≤ span R (ranks s.length R) m₀ :=
    span_large (Nat.one_le_cast.mpr g₀.large) (rank_count _ g₀.large).1 _
  refine τ.lower_sewn ?_ (windows he) ?_
  · intro i hx
    have ht := start_off hx
    have hh := (M.cell_mem.mp hx).1
    change dist (axis 1 z) ((g₀.startPos d m₀ τ).cell i) < v - 2*span R (ranks s.length R) m₀ at hh
    rw [start_cell ht] at hh
    exact g₀.covered_by τ ht (by linarith only [hr,hh])
  intro j hj i hb
  apply M.cell_mem.mpr
  apply hi
  have hh : L.level i ≤ h+1 := hb.descends.bound
  change dist (axis 1 z) ((g₀.startPos d m₀ τ).cell i) ≤ _
  rw [start_cell hh]
  let w : L.Index := .inr (τ.top j (windows he hj))
  have ht : dist (axis 1 z) (point L ℓ (h+1) w) ≤ e := (in_window (i := w) rfl).mp hj
  have hx := below_near (ℓ := ℓ) (N := h+1) g₀.regular hb
  change dist (point L ℓ (h+1) w) _ < size m ℓ (h+1) (h+1)/2 at hx
  rw [size_self] at hx
  linarith only [hr,ht,hx,dist_triangle (axis 1 z) (point L ℓ (h+1) w) (point L ℓ (h+1) i)]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
