module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Branch
import Mathlib.Tactic.Positivity

/-! The forest estimate survives the inserted bounded observation and uses the original count of endpoints and marks. -/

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
variable (z : Layer R T A B x)
variable {K L q : ℝ}

theorem leaf_cost (i : Leg s) :
    Tree.cost (rooted hν e F G h z) (.inl i) = prediction
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val (Wall.radius R T (x.1 i).2.1.val) := by
  rw [Tree.cost,rooted_leg,exitAt]
  simp only [Network.Diagram.Lattice.extra,pow_zero,one_mul]
  rfl

theorem reading_bound (hK : 1 ≤ K) (L : ℝ) (hq : 0 ≤ q) :
    ∃ C ≥ (1:ℝ), ∀ {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
      (h : Fits R T A B x) (z : Layer R T A B x),
      (∀ i : Leg s, prediction (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val
        (Wall.radius R T (x.1 i).2.1.val) ≤ K) →
      (∀ i : Chain s, ∀ Y : Test (entry R T B x (.inr i)),
        prediction (Wall.packet e F G (ν := ν) h.pos Y (s.2.2 i)).val (exitAt R T B x (.inr i)) ≤
          L * q^(s.2.2 i + 1) * prediction Y.val (entry R T B x (.inr i))) →
      |reading hν e F G h z| ≤ C^(endpoints s) * q^(marks s) := by
  obtain ⟨D,hD,hmerge⟩ := merge_bound
  have hM := hK.trans (le_max_left K L)
  refine ⟨D * max K L,hD.trans (le_mul_of_one_le_right (zero_le_one.trans hD) hM),?_⟩
  intro s B R A T x h z hleg hpacket
  let X := rooted hν e F G h z
  obtain ⟨hm,hr⟩ := hmerge h z X
  refine (hr hν).trans (Forest.cost_bound h.valid h.outer h.finer hM hD hq
    (Tree.cost X) (Tree.cost_nonneg X) ?_)
  intro i
  cases i with
  | inl i =>
    rw [Forest.no_child_leg h.outer h.finer i,Forest.length,pow_zero,card_empty,pow_zero,
      prod_empty,mul_one,mul_one,mul_one]
    exact (leaf_cost hν e F G h z i).trans_le ((hleg i).trans (le_max_left _ _))
  | inr i =>
    have h₁ := hpacket i (join h z (.inr i) X)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right K L) (pow_nonneg hq (s.2.2 i + 1)))
      (prediction_nonneg (join h z (.inr i) X).val (entry R T B x (.inr i)))
    have h₃ := mul_le_mul_of_nonneg_left (hm (.inr i))
      (mul_nonneg (zero_le_one.trans hM) (pow_nonneg hq (s.2.2 i + 1)))
    have he : X (.inr i) = Wall.packet e F G (ν := ν) h.pos
        (join h z (.inr i) X) (s.2.2 i) := rooted_chain hν e F G h z i
    rw [Tree.cost,he,mul_assoc (max K L * _)]
    exact h₁.trans (h₂.trans h₃)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
