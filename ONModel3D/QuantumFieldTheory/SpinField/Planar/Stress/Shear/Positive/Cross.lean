module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Decay

/-! Two radii on opposite sides of a radial pairing enter through
their product. This identity will also be used for the odd and even
parts of a translated magnetic pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter Stress.Geometry Matrix
open scoped Topology RealInnerProductSpace

open MeasureTheory Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Insertion.Radial (Space Good Word state vector pairing inner_vector)

variable {K : Kernel 2} {Δ B h : ℝ} {μ : FieldLaw 2}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}


variable {p q x y : Point 2} {r t a b : ℝ}

structure Fits (p q : Point 2) (r : ℝ) : Prop where
  proper : Proper p q
  first : r * radius p < 1
  second : r * radius q < 1

theorem Fits.reverse (hp : Fits p q r) : Fits (-q) (-p) r := by
  refine ⟨⟨neg_ne_zero.mpr hp.proper.2.1, neg_ne_zero.mpr hp.proper.1,
    mt neg_inj.mp hp.proper.2.2.symm⟩, ?_, ?_⟩
  · rw [radius_neg]; exact hp.second
  · rw [radius_neg]; exact hp.first

theorem Fits.turns (hp : Fits p q r) (k : Fin 4) :
    Fits ((turn k).mulVec p) ((turn k).mulVec q) r := by
  refine ⟨hp.proper.turns k, ?_, ?_⟩
  · rw [radius_mulVec (turn_orthogonal k)]; exact hp.first
  · rw [radius_mulVec (turn_orthogonal k)]; exact hp.second

theorem Fits.good (hp : Fits p q r) (ha : 0 < a) (har : a ≤ r) :
    Good (places p q a) := by
  refine ⟨injective_two ((smul_right_injective _ ha.ne').ne hp.proper.2.2), ?_, ?_⟩
  · intro i
    fin_cases i
    · exact smul_ne_zero ha.ne' hp.proper.1
    · exact smul_ne_zero ha.ne' hp.proper.2.1
  · intro i
    fin_cases i
    · change radius (a • p) < 1
      rw [radius_smul ha.le]
      exact (mul_le_mul_of_nonneg_right har (radius_pos hp.proper.1).le).trans_lt hp.first
    · change radius (a • q) < 1
      rw [radius_smul ha.le]
      exact (mul_le_mul_of_nonneg_right har (radius_pos hp.proper.2.1).le).trans_lt hp.second

def Balanced {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ℝ) (f g : ℝ → E) : Prop :=
  ∀ a b t : ℝ, 0 < a → a ≤ r → 0 < b → b ≤ r → 0 < t → t ≤ r →
    t ^ 2 = a * b → ⟪f a,g b⟫ = ⟪f t,g t⟫

theorem scaled_cross (hc : (magneticExtension K).IsConformal (fun _ => Δ))
    (hp : Fits p q r) (hx : Fits x y r) :
    Balanced r (scaled K Δ p q) (scaled K Δ x y) := by
  intro a b t ha har hb hbr ht htr he
  rw [scaled_inner hc hx.proper.1 hx.proper.2.1 ha hb one_pos
      (hp.good ha har) (hx.good hb hbr),
    scaled_inner hc hx.proper.1 hx.proper.2.1 ht ht one_pos
      (hp.good ht htr) (hx.good ht htr), ← sq t, he]

namespace Balanced

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f g j : ℝ → E}

theorem symm (h : Balanced r f g) : Balanced r g f := by
  intro a b t ha har hb hbr ht htr he
  rw [real_inner_comm, h b a t hb hbr ha har ht htr (he.trans (mul_comm a b)), real_inner_comm]

theorem add (h : Balanced r f g) (h' : Balanced r j g) : Balanced r (fun x => f x + j x) g := by
  intro a b t ha har hb hbr ht htr he
  rw [inner_add_left, inner_add_left, h a b t ha har hb hbr ht htr he,
    h' a b t ha har hb hbr ht htr he]

theorem sub (h : Balanced r f g) (h' : Balanced r j g) : Balanced r (fun x => f x - j x) g := by
  intro a b t ha har hb hbr ht htr he
  rw [inner_sub_left, inner_sub_left, h a b t ha har hb hbr ht htr he,
    h' a b t ha har hb hbr ht htr he]

theorem smul (h : Balanced r f g) (c : ℝ) : Balanced r (fun x => c • f x) g := by
  intro a b t ha har hb hbr ht htr he
  rw [real_inner_smul_left, real_inner_smul_left, h a b t ha har hb hbr ht htr he]

end Balanced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
