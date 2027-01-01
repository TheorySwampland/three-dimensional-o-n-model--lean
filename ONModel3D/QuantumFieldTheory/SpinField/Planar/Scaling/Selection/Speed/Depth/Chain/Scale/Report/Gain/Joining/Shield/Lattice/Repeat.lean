module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Revisit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.High
import Mathlib.Tactic.Linarith

/-! A complete inner screen for every query that permits a further
renewal. The top generation of the cut keeps its true positions. -/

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

open Raw.Exchange (patch)
open Layer (Board)
open Layer.Spot (Interior)
variable [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U]
    {E : Query L s.length ℓ N v R o → Raw.Weight L.region (L.State B U)}
local notation "V₀" => probes σ b₀ s (g.dossier d mask) E u

local notation "q₀" => g.dossier d mask u
local notation "q₁" => g.dossier d mask w
open Raw.Exchange (Access)
open Layer.Spot (Schedule Repeat)

omit [Fintype B] [Fintype U] [MeasurableSpace B] [MeasurableSpace U]
    [MeasurableSingletonClass B] [MeasurableSingletonClass U] in
theorem elevated (hd : Jump m R (ranks s.length R) m₀ d)
    (hu : d ≤ L.level i₀) : (g.dossier d mask u).Above (L.level i₀-d) where
  mothers _ hj := by
    have hv : L.level _ = L.level i₀ := (mem_group.mp hj).1
    rw [hv]
    exact Nat.sub_lt (hd.positive.trans_le hu) hd.positive
  middle j hj := by
    have hv : L.level j+d = L.level i₀ := (mem_filter.mp hj).2.1
    omega

theorem repeat_cut (hc : Disclosure (b₀ ∘ Prod.snd) s)
    (hx : ∀ p, dist (Z₀).z p ≤ 11*(M).width u/30 → Inside Z₀ hs p) :
    Layer.Spot.Interior P₀ u hs E where
  away := by
    refine disjoint_left.mpr fun i hi he => (mem_sdiff.mp he).2 ?_
    have ht : dist ((M).center u) (loc m ℓ N i) < 19*(M).width u/30 :=
      (mem_filter.mp hi).2.1
    apply g.spin u.property
    change dist ((M).center u) _ ≤ (M).width u
    linarith only [ht,(M).width_pos u]
  inside := by
    apply (P₀).cell_mem.mpr
    apply hx
    change dist (point L ℓ N i₀) ((P₀).cell i₀) ≤ _
    rw [renew_top rfl,dist_self]
    linarith only [(M).width_pos u]
  cover := repeat_cover hc hx
  keep := repeat_keep (elevated hd hu) hx

def repeatAt (g : Scene L ℓ N v R o σ)
    (b₀ : U → B) (hc : Disclosure (b₀ ∘ Prod.snd) s) (ho : g.Order mask D)
    (hd : Jump m R (ranks s.length R) m₀ d)
    (u : Query L s.length ℓ N v R o) (hu : d ≤ L.level (source u.val))
    (E : Query L s.length ℓ N v R o → Raw.Weight L.region (L.State B U)) :
    Repeat (g.dossier d mask) σ b₀ (g.renewed mask d u) D ((g.mesh mask).limit u)
      (11*(g.mesh mask).width u/30) u E where
  position := g.repeatPos mask b₀ hd u hu
  arrived := returned_schedule ho hd hu (elevated hd hu)
  cut _ _ _ hx := repeat_cut hc hx

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
