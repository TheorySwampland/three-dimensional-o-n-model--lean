module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Functions.Action

/-! Average a signed direction over simultaneous spatial and
alphabet relabelings. This retains its locality and its pointwise
zero mass and gives exact covariance on every field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry

open Reference MeasureTheory Filter Stress Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3 point_linear spin)
open Meet.Restart.Tagged.Omit (transform spatial internal)
open QFTInfra.Foundation
open scoped ENNReal Classical

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ a : ℝ}
    {V : Field 2 → A → ℝ} (φ : Group3 →* Equiv.Perm A)

def pull (g : Group3) (V : Field 2 → A → ℝ) (ω : Field 2) (b : A) :=
  V (transform g ω) ((φ g).symm b)

def average (V : Field 2 → A → ℝ) (ω : Field 2) (b : A) :=
  (Fintype.card Group3:ℝ)⁻¹ * ∑ g, pull φ g V ω b

theorem pull_variation (g : Group3) (V : Field 2 → A → ℝ) (ω : Field 2) :
    Variation (pull φ g V) ω = Variation V (transform g ω) :=
  (φ g).symm.sum_comp (fun b => |V (transform g ω) b|)

theorem average_variation (V : Field 2 → A → ℝ) (ω : Field 2) :
    Variation (average φ V) ω ≤
      (Fintype.card Group3:ℝ)⁻¹ * ∑ g, Variation V (transform g ω) := by
  simp only [Variation,average,abs_mul,abs_of_nonneg
    (by positivity : 0 ≤ (Fintype.card Group3:ℝ)⁻¹),← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun b _ =>
    Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  rw [Finset.sum_comm]
  exact le_of_eq (Finset.sum_congr rfl fun g _ => pull_variation φ g V ω)

theorem average_bounded {C : ℝ} (hb : ∀ ω, Variation V ω ≤ C) (ω : Field 2) :
    Variation (average φ V) ω ≤ C := by
  refine (average_variation φ V ω).trans
    ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ)
      fun g _ => hb (transform g ω)) (by positivity : 0 ≤ (Fintype.card Group3:ℝ)⁻¹)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,inv_mul_cancel_left₀ (by positivity)]

omit [Fintype A] in
theorem average_invariant (V : Field 2 → A → ℝ) (ω : Field 2) (g : Group3) (b : A) :
    average φ V (transform g ω) ((φ g).symm b) = average φ V ω b := by
  refine congrArg (_ * ·) (Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun u => ?_)
  simp only [pull,transform_product,Equiv.coe_mulLeft,map_mul]
  rfl

theorem local_transform (g : Group3) (a : ℝ) :
    @Measurable (Field 2) (Field 2) (information (core a)) (information (core a))
      (transform g) := by
  unfold information
  apply measurable_comap_iff.mpr
  let _ : MeasurableSpace (Field 2) := information (core a)
  apply Measurable.of_eval
  intro f
  refine evaluate (f := spatial g.1 (internal g.2 f.val)) fun x hx => ?_
  change spin g.2 (f.val ((point_linear g.1).symm x)) = 0
  rw [f.property _ ?_,map_zero]
  simpa only [core,Set.mem_ofPred_eq,LinearIsometryEquiv.norm_map] using hx

omit [Fintype A] in
theorem average_inside (hv : ∀ b, Measurable[information (core a)] fun ω => V ω b) (b : A) :
    Measurable[information (core a)] fun ω => average φ V ω b :=
  (Finset.measurable_sum _ fun g _ => (hv ((φ g).symm b)).comp (local_transform g a)).const_mul _

theorem average_centered (hv : ∀ ω, ∑ b, V ω b = 0) (ω : Field 2) :
    ∑ b, average φ V ω b = 0 := by
  simp only [average,← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (g : Group3) : ∑ b, pull φ g V ω b = 0 :=
    ((φ g).symm.sum_comp (V (transform g ω))).trans (hv _)
  simp only [h,Finset.sum_const_zero,mul_zero]

theorem tangent (hi : ∀ b, Measurable[information (core a)] fun ω => V ω b)
    (hc : ∀ ω, ∑ b, V ω b = 0) (hb : ∃ C, ∀ ω, Variation V ω ≤ C) :
    Tangent μ a φ (average φ V) := by
  obtain ⟨C,hC⟩ := hb
  exact ⟨average_inside φ hi,.of_forall (average_invariant φ V),average_centered φ hc,
    C,average_bounded φ hC⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Symmetry
end
