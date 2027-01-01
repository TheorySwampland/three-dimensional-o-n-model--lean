module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Bound
import Mathlib.Tactic.Positivity

/-! Propagate bounded replacements up the tree, keeping the single active route linear in the designated observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Tree
open scoped Topology Classical
open Network.Eliminate (low)
variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)

open QFTInfra.Foundation (Point)
open Stress (position)
open Network.Mobius.Table (position_sub)
variable {O : Set (Point 2)} {p : Option (Chain s)}

open Network.Diagram.Forest (children subtree length)
variable {i j : Branch s} {a : Option (Branch s)}

variable {I : Type} [Nonempty I] {v : I → Observable}
    (hv : ∀ t, IsBoundedObservable (v t))
    (hl : ∀ t, DependsOn (v t) (position (spacing T) ⁻¹' O))
    (g : Place R A B x p O) {K L D : ℝ}

variable (hb : ∀ t σ, |v t σ| ≤ 1)
    (hK : 1 ≤ K)
    (hleg : ∀ i : Leg s, Local ν (box (exitAt R T B x (.inl i)))
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val K)
    (hwall : ∀ i : Chain s, ∀ j ≤ s.2.2 i, let r := B^j * entry R T B x (.inr i)
      Treated ν e (F r) (G r) L)
local notation "M" => fee A B x K (expense κ L)

include hK hleg hwall in
theorem reach (i : Branch s) :
    Load ν (box (exitAt R T B x i)) v
      (fun t => (rooted hν e F G h (install h g (v t) (hv t).1 (hb t) (hl t)) i).val)
      (under A B x p i) (M i) := by
  induction i using WellFounded.induction
      (measure (fun j => (subtree A B x univ j).card)).wf with
  | h i ih =>
    cases i with
    | inl i =>
      rw [fee_leaf h]
      simp only [rooted_leg]
      obtain ⟨W,he,hw⟩ := hleg i
      exact ⟨fun _ => ⟨W,hw,fun _ => he⟩,fun hu => (under_leg h _ hu).elim⟩
    | inr i =>
      let t₀ : Branch s := .inr i
      let Z := fun t => rooted hν e F G h (install h g (v t) (hv t).1 (hb t) (hl t))
      let U := fun t => join h (install h g (v t) (hv t).1 (hb t) (hl t)) t₀ (Z t)
      have hu : Load ν (box (entry R T B x t₀)) v (fun t => (U t).val)
          (under A B x p t₀) (∏ j ∈ kids A B x t₀, M j) := by
        have hp := fold_load hν h hv hl g (some t₀) (C := M)
          (f := fun j t => (Z t j).val)
          (fun j hj => ih j (Forest.child_subtree_card_lt h.outer h.finer hj))
        have he : (fun t => (U t).val) = fun t => foldAt A B x p T (some t₀) (v t)
            (fun j => (Z t j).val) := by
          funext t σ
          rw [foldAt,Pi.mul_apply,Finset.prod_apply]
          rfl
        rw [he]
        exact hp.mono (boxes_fit h g t₀) le_rfl
      have hw := packet_load h.pos (hwall i) hu hv
      rw [fee_step h]
      simp only [rooted_chain]
      refine hw.mono (Set.Subset.rfl) (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans (expense_ge _ _)) _) hK)
        (prod_nonneg fun _ _ => fee_nonneg hK (expense_ge _ _) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
