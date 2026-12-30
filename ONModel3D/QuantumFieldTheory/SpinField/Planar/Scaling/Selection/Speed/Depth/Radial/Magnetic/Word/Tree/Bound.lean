module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Branch

/-! Charge each edge of the lattice forest once. The constant depends
on one leaf bound and the cost of the last mark, independent of the
number of interior marks and of the nesting depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)

variable {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)]
    (hν : IsFreeBoundaryState betaChi ν)
    (e : OrthonormalBasis κ ℝ (low Q Δ d)) (F : ∀ i, κ → Test i) (G : ℕ → κ → Outer)
    (h : Fits R T A B x)
    {K L q : ℝ}

theorem cost_leg (i : Leg s) :
    cost (result hν e F G h) (.inl i) = prediction
      (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val (Wall.radius R T (x.1 i).2.1.val) := by
  rw [cost,result_leg,exitAt]
  simp only [Lattice.extra,pow_zero,one_mul]
  rfl

theorem value_bound (hK : 1 ≤ K) (L : ℝ) (hq : 0 ≤ q) :
    ∃ C ≥ (1:ℝ), ∀ {s : Shape} {B : ℕ} {R : Spacing} {A T : ℝ} {x : Data s}
      (h : Fits R T A B x),
      (∀ i : Leg s, prediction (leg hν R T (x.1 i).2.1 (x.1 i).2.2).val
        (Wall.radius R T (x.1 i).2.1.val) ≤ K) →
      (∀ i : Chain s, ∀ Y : Test (entry R T B x (.inr i)),
        prediction (Wall.packet e F G (ν := ν) h.pos Y (s.2.2 i)).val (exitAt R T B x (.inr i)) ≤
          L * q^(s.2.2 i + 1) * prediction Y.val (entry R T B x (.inr i))) →
      |value hν e F G h| ≤ C^(endpoints s) * q^(marks s) := by
  obtain ⟨D,hD,hmerge⟩ := merge_cost
  have hM := hK.trans (le_max_left K L)
  refine ⟨D * max K L,hD.trans (le_mul_of_one_le_right (zero_le_one.trans hD) hM),?_⟩
  intro s B R A T x h hleg hpacket
  let X := result hν e F G h
  obtain ⟨hm,hr⟩ := hmerge h X
  refine (hr hν).trans (Forest.cost_bound h.valid h.outer h.finer hM hD hq
    (cost X) (cost_nonneg X) ?_)
  intro i
  cases i with
  | inl i =>
    rw [Forest.no_child_leg h.outer h.finer i,Forest.length,pow_zero,card_empty,pow_zero,
      prod_empty,mul_one,mul_one,mul_one]
    exact (cost_leg hν e F G h i).trans_le ((hleg i).trans (le_max_left _ _))
  | inr i =>
    have h₁ := hpacket i (merge h (.inr i) X)
    have h₂ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right K L) (pow_nonneg hq (s.2.2 i + 1)))
      (prediction_nonneg (merge h (.inr i) X).val (entry R T B x (.inr i)))
    have h₃ := mul_le_mul_of_nonneg_left (hm (.inr i))
      (mul_nonneg (zero_le_one.trans hM) (pow_nonneg hq (s.2.2 i + 1)))
    have he : X (.inr i) = Wall.packet e F G (ν := ν) h.pos
        (merge h (.inr i) X) (s.2.2 i) := result_chain hν e F G h i
    rw [cost,he,mul_assoc (max K L * _)]
    exact h₁.trans (h₂.trans h₃)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
