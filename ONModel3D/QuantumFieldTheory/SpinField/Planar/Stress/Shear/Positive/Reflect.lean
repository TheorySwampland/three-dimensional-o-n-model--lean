module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive.Shift

/-! Reflect the second copy of a shifted pair. A pairing at two equal
radii t is a fixed exterior experiment at width a t². The odd and
second differences have the exact powers 2Δ+1 and 2Δ+2 in norm. -/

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


variable {p q x y : Point 2}

def oddPart (K : Kernel 2) (Δ : ℝ) (p q : Point 2) (h : ℝ) : Magnetic K Δ :=
  scaled K Δ p q h - scaled K Δ (-q) (-p) h

theorem Proper.reverse (hp : Proper p q) : Proper (-q) (-p) :=
  ⟨neg_ne_zero.mpr hp.2.1, neg_ne_zero.mpr hp.1, mt neg_inj.mp hp.2.2.symm⟩

theorem Proper.good (hp : Proper p q) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Good (places p q t) :=
  eventually_good hp.1 hp.2.1 hp.2.2

theorem Proper.center (hp : Proper p q) : Proper (half p q) (-(half p q)) :=
  proper_diameter (half_ne hp.2.2)

theorem reflected_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hp : Proper p q) (hx : Proper x y) :
    PowerBound (fun t => ⟪oddPart K Δ p q t, scaled K Δ x y t⟫) (2*(2*Δ+1)) ∧
    PowerBound (fun t => ⟪even K Δ p q t, scaled K Δ x y t⟫) (2*(2*Δ+2)) := by
  obtain ⟨a, ha, hb⟩ := partner_exterior hx.1 hx.2.1
  have hd := partner_distinct hx.2.2 ha
  have he (j : Fin 2) := shift_bound hν hS h ![j,j] hd hb hp.2.2
  have hc := magneticExtension_conformal hν hS h
  have h₁ := (((he 0).1.add (he 1).1).scale ha).square
  have h₂ := (((he 0).2.add (he 1).2).scale ha).square
  constructor
  · apply (h₁.const_mul (partnerFactor Δ a x y)).congr
    filter_upwards [self_mem_nhdsWithin, hp.good, hx.good, hp.reverse.good] with t ht hf hg hi
    change 0 < t at ht
    rw [oddPart, inner_sub_left, scaled_inner hc hx.1 hx.2.1 ht ht ha hf hg,
      scaled_inner hc hx.1 hx.2.1 ht ht ha hi hg, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  · apply (h₂.const_mul (partnerFactor Δ a x y)).congr
    filter_upwards [self_mem_nhdsWithin, hp.good, hx.good, hp.reverse.good, hp.center.good]
      with t ht hf hg hi hj
    change 0 < t at ht
    rw [even, inner_sub_left, inner_add_left, real_inner_smul_left,
      scaled_inner hc hx.1 hx.2.1 ht ht ha hf hg,
      scaled_inner hc hx.1 hx.2.1 ht ht ha hi hg,
      scaled_inner hc hx.1 hx.2.1 ht ht ha hj hg]
    simp only [Fin.sum_univ_two]
    ring

theorem odd_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hp : Proper p q) : PowerBound (oddPart K Δ p q) (2*Δ+1) := by
  apply PowerBound.of_norm_sq
  apply ((reflected_bound hν hS h hp hp).1.sub (reflected_bound hν hS h hp hp.reverse).1).congr
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rhs; rw [oddPart]
    rw [inner_sub_right]

theorem even_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hp : Proper p q) : PowerBound (even K Δ p q) (2*Δ+2) := by
  have h₁ := (reflected_bound hν hS h hp hp).2
  have h₂ := (reflected_bound hν hS h hp hp.reverse).2
  have h₃ := (reflected_bound hν hS h hp hp.center).2
  apply PowerBound.of_norm_sq
  apply ((h₁.add h₂).sub (h₃.const_mul 2)).congr
  exact Eventually.of_forall fun t => by
    dsimp only
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs => rhs; rw [even]
    rw [inner_sub_right, inner_add_right, real_inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Positive
end
