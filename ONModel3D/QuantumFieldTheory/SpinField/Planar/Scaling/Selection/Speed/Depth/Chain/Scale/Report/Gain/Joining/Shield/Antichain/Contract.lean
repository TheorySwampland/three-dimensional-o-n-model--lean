module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Combine

/-! Transpose the private parent array into the signed letter
activity. Its norm cost is that of the multilinear placement alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory Reference
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical.TreeLaw

attribute [local instance 2000] indexDecidable stopDecidable nodeDecidable

variable {B Ω : Type} {m : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

variable [Fintype B] (q : Law B) (K : Rules B m) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z)
    (g : (↥A → B) → ℝ)

variable {j : ℕ} {S : Finset ↥L.nodes}

open Precision (Activity)
open Precision.Lift (push placed combine combine_cost)

variable {X Y E : Type} [Fintype X] [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {T G : ι → Type} [∀ i, Fintype (T i)] [∀ i, NormedAddCommGroup (G i)]
    [∀ i, NormedSpace ℝ (G i)]

theorem through (O : E →ₗ[ℝ] ℝ) (p : X → Law Y) (d : X → E) (f : Y → ℝ) :
    (∑ x, O (d x) * (p x).mean f) = ∑ y, O (push p d y) * f y := by
  simp only [push,Law.mean,map_sum,map_smul,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [mul_left_comm,← mul_assoc]

theorem contract (hl : L.Separate)
    (hd : (A : Set L.Index).Pairwise fun i k => Disjoint (below L i) (below L k))
    (hs : S ⊆ layer A (j+1))
    (O : E →ₗ[ℝ] ℝ) (M : ContinuousMultilinearMap ℝ G E) (d : ∀ i, T i → G i)
    (x : (∀ i, T i) → ↥L.nodes → B) (y : ↥L.nodes → B)
    (h : ∀ z, ∀ i ∉ children S, x z i = y i) :
    let D := combine M d (channels q K S ∘ x)
    (∑ z, O (placed M d z) * later q K ha g j (x z)) =
      ∑ w, O (D w) * rest q K ha g j S (plug S y w) ∧
    Activity.size D ≤ ‖M‖ * ∏ i, Activity.size (d i) := by
  refine ⟨?_,combine_cost ..⟩
  simp_rw [fun z => portion_eq q K ha g hl hd hs (h z)]
  exact through O (channels q K S ∘ x) (placed M d) (rest q K ha g j S ∘ plug S y)

end Physical.TreeLaw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
