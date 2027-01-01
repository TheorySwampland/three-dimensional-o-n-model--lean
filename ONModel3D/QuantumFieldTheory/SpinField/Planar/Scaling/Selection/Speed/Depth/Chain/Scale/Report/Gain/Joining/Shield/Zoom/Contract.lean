module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Focus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Contract

/-! Transpose the same parent law when only active unconstrained
registers are common to the candidate inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical
open Frontier.Letter.Physical (daughter below below_self below_closed indexDecidable stopDecidable)
open Frontier.Letter.Physical.TreeLaw (live first_live child_live nodeDecidable)
attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {m r j l : ℕ} {L : Experiment.Layout m} {A : Finset L.Index}
    {i u : ↥L.nodes} {d : ↥(box m)}

open UniqueCFT.Report (Law)
open Frontier.Letter.Physical.TreeLaw (Rules chain stops)
open Frontier (Ordered)
open Carrier.Spin (Central)
variable {B : Type} [Fintype B] (q : Law B) (K : Rules B m)
    (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (g : (↥A → B) → ℝ)
    {S : Finset ↥L.nodes}

open Frontier.Letter.Physical.TreeLaw (later layer channels children plug rest portion_eq channels_same through)

theorem focused_portion (hc : ∀ j, Central m r (K j)) (hl : L.Separate)
    (hd : (A : Set L.Index).Pairwise fun i k =>
      Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L k))
    (hs : S ⊆ layer A (j+1)) {x y : ↥L.nodes → B}
    (h : ∀ i ∈ focus A r j, i ∉ children S → x i = y i) :
    later q K ha g j x =
      (channels q K S x).mean (rest q K ha g j S ∘ plug S y) := by
  let w := fun i => if i ∈ children S then x i else y i
  have hp : ∀ i ∈ children S, w i = x i := fun _ hi => ite_eq_left hi
  have hu : ∀ i ∉ children S, w i = y i := fun _ hi => ite_eq_right hi
  have he : later q K ha g j x = later q K ha g j w := by
    apply later_focus q K ha g hc
    intro i hi
    by_cases hh : i ∈ children S
    · exact (hp i hh).symm
    exact (h i hi hh).trans (hu i hh).symm
  rw [he,portion_eq q K ha g hl hd hs hu,channels_same q K hp]

open Precision (Activity)
open Precision.Lift (push placed combine combine_cost)

variable {X Y E : Type} [Fintype X] [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {T G : ι → Type} [∀ i, Fintype (T i)] [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)]

theorem contract (hc : ∀ j, Central m r (K j)) (hl : L.Separate)
    (hd : (A : Set L.Index).Pairwise fun i k => Disjoint (Frontier.Letter.Physical.below L i) (Frontier.Letter.Physical.below L k))
    (hs : S ⊆ layer A (j+1))
    (O : E →ₗ[ℝ] ℝ) (M : ContinuousMultilinearMap ℝ G E) (d : ∀ i, T i → G i)
    (x : (∀ i, T i) → ↥L.nodes → B) (y : ↥L.nodes → B)
    (h : ∀ z, ∀ i ∈ focus A r j, i ∉ children S → x z i = y i) :
    let D := combine M d (channels q K S ∘ x)
    (∑ z, O (placed M d z) * later q K ha g j (x z)) =
      ∑ w, O (D w) * rest q K ha g j S (plug S y w) ∧
    Activity.size D ≤ ‖M‖ * ∏ i, Activity.size (d i) := by
  refine ⟨?_,combine_cost ..⟩
  simp_rw [fun z => focused_portion q K ha g hc hl hd hs (h z)]
  exact through O (channels q K S ∘ x) (placed M d) (rest q K ha g j S ∘ plug S y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
