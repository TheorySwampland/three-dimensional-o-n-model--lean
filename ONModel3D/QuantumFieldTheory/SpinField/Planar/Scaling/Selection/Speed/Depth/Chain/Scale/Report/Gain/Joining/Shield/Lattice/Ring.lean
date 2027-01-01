module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Loop
import Mathlib.Tactic.Linarith

/-! A crossing at the stopping level must pass through the ring of
retained letters. The small displacement from a cell to the center
of its upper ancestor is charged on both sides. -/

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

open History (Disclosure)
open Layer.Sensor (board label)
open Layer.Spot (probes)
open Raw (Evidence Draw)
open Frontier.Letter.Physical (extract stopped common)
variable {x₀ y₁ : Draw L.region (L.State B U)}
    {hd : Jump m R (ranks s.length R) m₀ d}
    {hu : d ≤ L.level (source u.val)}

local notation "M" => g.mesh mask
local notation "Z₀" => g.renewed mask d u
local notation "P₀" => g.repeatPos mask b₀ hd u hu
local notation "i₀" => source u.val

theorem in_ring (hl : L.level j+d = L.level i₀)
    (h₁ : (M).width u / 3 ≤ dist ((M).center u) (point L ℓ N j))
    (h₂ : dist ((M).center u) (point L ℓ N j) ≤ 2*(M).width u/3) :
    j ∈ (g.dossier d mask u).middle := by
  have hj : L.level j ≤ L.level i₀ := by omega
  have he : dist ((M).center u) (point L ℓ N j) ≤ (M).width u := by
    linarith only [h₂,(M).width_pos u]
  exact mem_filter.mpr ⟨g.node u.property hj he,hl,h₁,h₂⟩

theorem stop_ancestor (hi : L.level i₀-d < L.level i)
    (hj : j ∈ children L i) (he : L.level j = L.level i₀-d)
    (hc : ¬ (Inside Z₀ hs ((P₀).cell i) ↔ Inside Z₀ hs ((P₀).cell j))) :
    ∃ k, L.level k = L.level i₀ ∧ Below L k i := by
  by_contra hh
  have hf : (P₀).cell i = beyond (Z₀).z (Z₀).outer := by
    exact (ite_eq_right hi.not_ge).trans (dite_eq_right hh)
  have hn : ¬ Inside Z₀ hs ((P₀).cell i) := by
    rw [hf]
    exact fun h => (beyond_dist _ _).not_ge h.1.le
  have hx : Inside Z₀ hs ((P₀).cell j) := by
    by_contra hj'
    exact hc (iff_of_false hn hj')
  rw [renew_low he.le] at hx
  have hd' : dist ((M).center u) (point L ℓ N j) < 19*(M).width u/30 := hx.1
  have ha : dist ((M).center u) (point L ℓ N j) ≤ (M).width u := by
    linarith only [hd',(M).width_pos u]
  obtain ⟨k,hk,hb⟩ := mem_forest.mp
    (g.node u.property (he.le.trans (Nat.sub_le _ _)) ha)
  have hk' := (mem_group.mp hk).1
  have := child_layer hj
  have := hd.positive
  exact hh ⟨k,hk',climb g.separate hj (by omega) hb⟩

theorem stop_cross (hi : L.level i₀-d < L.level i)
    (hj : j ∈ children L i) (he : L.level j = L.level i₀-d)
    (hc : ¬ (Inside Z₀ hs ((P₀).cell i) ↔ Inside Z₀ hs ((P₀).cell j)))
    (hx : ∀ p, dist (Z₀).z p ≤ 11*(M).width u/30 → Inside Z₀ hs p) :
    j ∈ (g.dossier d mask u).middle := by
  obtain ⟨k,hk,hb⟩ := stop_ancestor hi hj he hc
  have hm : (P₀).cell i = point L ℓ N k := assigned_high g.separate hi hk hb
  rw [hm,renew_low he.le] at hc
  have hs' := below_near (ℓ := ℓ) (N := N) g.regular (hb.trans (child_under hj))
  rw [hk] at hs'
  change dist _ _ < (M).side u/2 at hs'
  have h := renew_room (g := g) (mask := mask) (u := u)
  have ht := dist_triangle ((M).center u) (point L ℓ N k) (point L ℓ N j)
  have hr := dist_triangle ((M).center u) (point L ℓ N j) (point L ℓ N k)
  rw [dist_comm (point L ℓ N j) (point L ℓ N k)] at hr
  refine in_ring (by rw [he,Nat.sub_add_cancel hu]) ?_ ?_
  · by_contra! h'
    exact hc (iff_of_true (hx _ (by change dist ((M).center u) _ ≤ _; linarith only [h,h',hr,hs',(M).width_pos u]))
      (hx _ (by change dist ((M).center u) _ ≤ _; linarith only [h',(M).width_pos u])))
  by_cases h' : Inside Z₀ hs (point L ℓ N k)
  · have hf : dist ((M).center u) (point L ℓ N k) < 19*(M).width u/30 := h'.1
    linarith only [h,hs',hf,ht,(M).width_pos u]
  have hv : Inside Z₀ hs (point L ℓ N j) := by
    by_contra hv
    exact hc (iff_of_false h' hv)
  have hf : dist ((M).center u) (point L ℓ N j) < 19*(M).width u/30 := hv.1
  linarith only [hf,(M).width_pos u]

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
