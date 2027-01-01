module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Loop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Discard
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Stopped

/-! A switch of subtrees preserves every upper grade when all the
crossing daughter letters are fixed. This is only needed above the
stopping layer. -/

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


open Raw.Exchange (patch splice)
open Layer (rangeTo mem_rangeTo)
open Layer.Delete (shrink)
variable {q : Spot L s.length} {V : Finset L.Index}

theorem top_code (ha : q.Above a)
    (hx : (q.known σ b₀ s).same x₀ y₁)
    (hc : ∀ i j, a < L.level i → j ∈ children L i → ¬ (i ∈ V ↔ j ∈ V) →
      (board σ b₀).label j x₀ y₁) :
    (q.known σ b₀ s).code x₀.2 (Raw.Exchange.patch V x₀.2 y₁.2) := by
  let U₀ := univ.filter fun i => a < L.level i
  let B₀ := shrink (board σ b₀) U₀
  have ht : B₀.Cross ∅ V x₀ y₁ := by
    constructor
    · exact fun i j he hm => hc i j (mem_filter.mp he.1).2 he.2 hm
    rintro (p|z) j he _
    · exact (Nat.not_lt_zero _ (mem_filter.mp he.1).2).elim
    exact (notMem_empty _ he.2).elim
  have den {i : L.Index} {x y : Draw L.region (L.State B U)}
      (hi : a < L.level i) (h : B₀.Cell i x y) :
      (board σ b₀).Cell i x y :=
    ⟨Layer.Delete.inputs (mem_filter.mpr ⟨mem_univ _,hi⟩) h.toInputs,h.atom⟩
  refine ⟨funext fun j => ?_,fun j hj => ?_⟩
  · by_cases hj : j.val ∈ V
    · exact (congrFun hx.2.1 j).trans (common (ht.new hj).atom)
    exact common (ht.old hj).atom
  have hi := ha.mothers _ (q.previous _ hj)
  by_cases h : source j ∈ V
  · exact (((q.remembers σ b₀ hj).same hx).trans (Issue.agree (den hi (ht.new h)))).2
  exact (Issue.agree (j := j) (den hi (ht.old h))).2

theorem still_code (hm : stopped q.middle b₀ y₁.2 = stopped q.middle b₀ x₀.2) :
    stopped q.middle b₀ (Raw.Exchange.patch V x₀.2 y₁.2) = stopped q.middle b₀ x₀.2 := by
  funext j
  by_cases hj : j.val ∈ V
  · exact (Layer.label_at (u := Raw.Exchange.patch V x₀.2 y₁.2) (v := y₁.2) (i := j.val)
      (ite_eq_left hj)).trans (congrFun hm j)
  exact Layer.label_at (ite_eq_right hj)

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
