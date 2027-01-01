module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Survey

/-! A visit below the stopping layer preserves the full reference
record. The only touched stopped letters are already known mothers
of the visiting query. -/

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

theorem revisit (hh : (q₀).Above (L.level i₀-d))
    (hw : (Z₀).use w) (hr : (q₁).raw ⊆ (q₀).raw) :
    Access (Λ := L.region) (V₀).full ((q₁).known σ b₀ s) (q₁).raw (q₁).tree := by
  have ht : L.level (source w.val)+d ≤ L.level i₀ := hw
  have hc := ((q₁).subtree σ b₀ (g.fits w))
  have hout (j) (hj : j ∈ (q₀).mothers) : j ∉ (q₁).tree := by
    have hv := hh.mothers _ hj
    exact fun h => hv.not_ge ((forest_level h).trans (Nat.le_sub_of_add_le ht))
  constructor
  · intro i hi hj
    have hp : (V₀).fixed.pins = ∅ := hh.no_pins
    rcases mem_union.mp hj with he|he
    · rcases mem_union.mp he with he|he
      · have ht : i.val ∈ (V₀).fixed.pins := mem_union_left _ he
        rw [hp] at ht
        exact (notMem_empty _ ht).elim
      exact ((mem_sdiff.mp he).2 (hr hi)).elim
    exact (notMem_empty _ he).elim
  intro x y he
  have ht' := hc.cross he
  refine ⟨⟨⟨funext fun j => common (ht'.old (hout _ j.property)).atom,?_⟩,rfl⟩,?_⟩
  · intro i hi
    exact (Issue.agree (j := i) (ht'.old (hout _ ((q₀).previous _ hi)))).2
  funext j
  by_cases hj : j.val ∈ (q₁).tree
  · have hm : L.level j.val+d = L.level i₀ := (mem_filter.mp j.property).2.1
    have hs : j.val ∈ (q₁).mothers := equal_group hj (by omega)
    exact (common (ht'.new hj).atom).symm.trans (congrFun he.2.1 ⟨_,hs⟩).symm
  exact (common (ht'.old hj).atom).symm

theorem returned_schedule (ho : g.Order mask D)
    (hd : Jump m R (ranks s.length R) m₀ d)
    (hu : d ≤ L.level i₀) (ha : (q₀).Above (L.level i₀-d)) :
    Schedule (g.dossier d mask) σ b₀ Z₀ D (11*(M).width u/30) (V₀).full (V₀).fixed := by
  refine schedule (g.reenter mask hd u hu) ho ?_
  intro w hw hl hh
  obtain ⟨hr,hm⟩ := returned hd hw hl hh
  have hc := (g.room d ho (Nat.zero_le R)).within (after ho hd hw) hr
  refine ⟨revisit ha hw (fun _ h => hc.1 (subset_neighborhood _ h)),?_,?_⟩
  · intro j hj he x y h
    exact (congrFun h.2 ⟨j,hm j hj he⟩).symm
  intro y _ hy hn
  exact (hn (show L.level (source y.val)+d ≤ L.level i₀ by omega)).elim

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
