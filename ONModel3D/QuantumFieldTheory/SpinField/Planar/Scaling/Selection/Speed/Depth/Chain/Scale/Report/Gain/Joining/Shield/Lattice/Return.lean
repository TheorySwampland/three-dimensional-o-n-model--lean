module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Arrival
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Loop
import Mathlib.Tactic.Linarith

/-! At a renewed visit, the smaller box is inside the reference box.
A mother at the top eligible level is in its middle ring, exactly
where the fixed record supplies it. -/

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

theorem returned (hj : Jump m R (ranks s.length R) m₀ d)
    (hw : (Z₀).use w) (hl : 11*(M).width u/30 < dist (Z₀).z ((M).center w))
    (hh : dist (Z₀).z ((M).center w) ≤ (Z₀).outer + (M).radius w/30) :
    dist ((M).center u) ((M).center w) + 2*(M).width w ≤ (M).width u ∧
    ∀ j ∈ group L (source w.val) R, L.level j = L.level i₀-d →
      j ∈ (g.dossier d mask u).middle := by
  have he : L.level (source w.val) + d ≤ L.level i₀ := hw
  have ht := hj.small (ℓ := ℓ) (N := N) g.positive g.large he
  have hz : (M).radius w ≤ (M).limit u / 100 :=
    (g.payment mask m₀ w le_rfl).trans
      (ht.trans (spacing_small (pow_pos g.large 2) ((M).limit_pos u)).2)
  rw [Mesh.limit] at hz
  have hp := (M).wide w
  change 5000*(M).width w ≤ (M).radius w at hp
  change 11*(M).width u/30 < dist ((M).center u) ((M).center w) at hl
  change dist ((M).center u) ((M).center w) ≤ 19*(M).width u/30 + (M).radius w/30 at hh
  refine ⟨by linarith only [hz,hp,hh,(M).width_pos u,(M).width_pos w],?_⟩
  intro j hw' hj'
  have hd : dist ((M).center w) (point L ℓ N j) ≤ (M).width w := group_dist hw'
  have hu : d ≤ L.level i₀ := by omega
  refine mem_filter.mpr ⟨g.node u.property (hj'.le.trans (Nat.sub_le _ _)) ?_,
    by rw [hj',Nat.sub_add_cancel hu],?_,?_⟩
  · change dist ((M).center u) _ ≤ (M).width u
    linarith only [hh,hz,hp,hd,(M).width_pos u,(M).width_pos w,
      dist_triangle ((M).center u) ((M).center w) (point L ℓ N j)]
  · change (M).width u/3 ≤ dist ((M).center u) _
    rw [dist_comm] at hd
    linarith only [hl,hz,hp,hd,(M).width_pos u,(M).width_pos w,
      dist_triangle ((M).center u) (point L ℓ N j) ((M).center w)]
  change dist ((M).center u) _ ≤ 2*(M).width u/3
  linarith only [hh,hz,hp,hd,(M).width_pos u,(M).width_pos w,
    dist_triangle ((M).center u) ((M).center w) (point L ℓ N j)]

theorem after (ho : g.Order mask D) (hj : Jump m R (ranks s.length R) m₀ d)
    (hw : (Z₀).use w) : D.level u < D.level w := by
  have he : L.level (source w.val) + d ≤ L.level i₀ := hw
  have := u.property.1
  have := hj.positive
  rw [ho.rank,ho.rank,epoch,epoch]
  omega

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
