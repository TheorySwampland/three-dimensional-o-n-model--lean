module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Strip.Cutoff

/-! Choose the physical insertion gap before going up the rectangle. Its exponential dependence on the height is retained explicitly in both bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle

open Filter MeasureTheory QFTInfra.Foundation Set
open Insertion (Tag eval vector Family)
open Half (Space gram)
open Critical.Rotation (PlaneInvariant Positive Spaced Start chart mirrorPair
  chart_injective prepend chainLabels)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror planeConfigRotation
  planeRotation rotationConfigEquiv_apply AngularOrderedSplit)
open scoped ComplexConjugate Topology InnerProductSpace
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {k l n : ℕ}
  {i j : Fin 3} {x : Config 2 k} {y : Config 2 l} {t r γ w θ : ℝ}

open Critical.Rotation (leftLabels rightLabels middleLabel positive_of_margin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (AngularPhysicalMargin)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (angularLinkDelay angularLinkDelay_le)
variable [f.NeBot]
open ConstructiveQFT.Model.Ising3D.ScalingLimit (AngularClusterMargin)
open Critical.Rotation (pair pane)
open Long.Profile (gain)
open Insertion (price price_one)
open Real (log exp)
variable {C q b δ : ℝ} {D : AngularOrderedSplit k} {a : Fin (2*k+2) → Tag}
  {h : Limit.Joint ν η f v}

omit [f.NeBot] in
theorem price_delay (C η : ℝ) (hδ : 0 < δ) (b : ℝ) :
    price C η (δ*exp (-b)) = price C η δ * exp (gain η*b) := by
  rw [price,price,Real.mul_rpow hδ.le (Real.exp_pos _).le,← Real.exp_mul]
  rw [show (-b) * -gain η = gain η*b by ring]
  simp only [mul_assoc]

omit [f.NeBot] in
theorem delay (hδ : 0 < δ) (hγ : 0 < γ) (hδγ : δ ≤ γ/2*exp (-1))
    (hδ' : δ ≤ 1) (hb : 0 < b) :
    0 < δ*exp (-b) ∧ δ*exp (-b) ≤ 1 ∧ δ*exp (-b) ≤ γ ∧
      δ*exp (-b) ≤ γ/2*exp (-(b+1)) := by
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb.le)
  have hl := mul_le_of_le_one_right hδ.le he
  have hg : δ ≤ γ := hδγ.trans ((mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by norm_num))).trans (half_le_self hγ.le))
  refine ⟨by positivity,hl.trans hδ',hl.trans hg,?_⟩
  rw [show -(b+1) = -1 + -b by ring,Real.exp_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hδγ (Real.exp_nonneg _)

omit [f.NeBot] in
theorem size_mul (k : ℕ) (B a b : ℝ) :
    size k (B*exp (a*b))^2 = size k B ^2 * exp ((2*((k:ℝ)+1)*a)*b) := by
  have he : size k (B*exp (a*b)) = size k B * exp (a*b)^(k+1) := by
    rw [size,size,mul_right_comm B,mul_pow]
  rw [he,mul_pow,← Real.exp_natCast_mul,← Real.exp_natCast_mul]
  push_cast
  ring_nf

theorem Ends.regular (E : Ends h i j D a w) (A : Family h i)
    (hij : i ≠ j) (hγ : 0 < γ) (hs : AngularPhysicalMargin D i j (2*w) γ)
    (ht : 0 < t) (htb : t ≤ γ/2 * exp (-(b+1))) (R : ℝ) (z : ℂ) (hz : z ∈ pane w b) :
    DifferentiableAt ℂ (approx E A t R) z := by
  have hi : z.re ∈ Icc (-(2*w)) (2*w) := abs_le.mp (by linarith [hz.1,abs_nonneg z.re])
  have hd (r : Fin 3) : DifferentiableAt ℂ (link h i j D t r) z :=
    link_diff h hij D r z hγ ht.le ((hs z.re hi).1 r) hz.2 htb
  exact pair.diff _ _ (E.left _ (by simpa only [Complex.conj_re] using hz.1)).1
    (E.right _ hz.1).1 (hd 0) (hd 1) (hd 2)

theorem Ends.norm (E : Ends h i j D a w) (A : Family h i) (ht : 0 < t)
    {R : ℝ} (hR : 0 ≤ R) (z : ℂ) (hz : z ∈ pane w b) :
    ‖approx E A t R z‖ ≤ E.C^2 * R^2 :=
  pair.size (A.norm_cut _ ht hR) (A.norm_cut _ ht hR)
    (E.left _ (by simpa only [Complex.conj_re] using hz.1)).2 (E.right _ hz.1).2
    (link_bound ..) (link_bound ..) (link_bound ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Angle
end
