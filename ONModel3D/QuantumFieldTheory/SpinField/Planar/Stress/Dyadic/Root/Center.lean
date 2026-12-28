module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Trim

/-! A change of depth in one oriented net. At fixed public randomness
its centered error costs at most twice the absolute root error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Trim

open NonGaussian

variable {ν : Grid.Law}

theorem center_dist {X Y : Observable}
    (hx : Integrable X ν.toMeasure) (hy : Integrable Y ν.toMeasure) :
    (∫ σ, |Grid.centered ν X σ - Grid.centered ν Y σ| ∂ν.toMeasure) ≤
      2 * ∫ σ, |Y σ - X σ| ∂ν.toMeasure := by
  let C := ∫ σ, Y σ - X σ ∂ν.toMeasure
  have hi : Integrable (fun σ => Grid.centered ν X σ - Grid.centered ν Y σ) ν.toMeasure :=
    (hx.sub (integrable_const _)).sub (hy.sub (integrable_const _))
  refine (integral_mono hi.abs ((hy.sub hx).abs.add (integrable_const |C|)) ?_).trans ?_
  · intro σ
    have he : Grid.centered ν X σ - Grid.centered ν Y σ = C - (Y σ - X σ) := by
      rw [Grid.centered,Grid.centered,show C = _ from integral_sub hy hx]
      ring
    simp only [he,Pi.add_apply,Pi.sub_apply]
    exact (abs_sub C _).trans_eq (add_comm ..)
  simp only [Pi.add_apply]
  rw [integral_add (hy.sub hx).abs (integrable_const |C|),integral_const,
    probReal_univ,one_smul,two_mul]
  exact add_le_add le_rfl abs_integral_le_integral_abs

variable {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {X Y : Ω → Observable}

omit [IsProbabilityMeasure π] in
theorem center_integrable
    (hx : Integrable (fun x : Ω × SpinConfiguration 2 => X x.1 x.2) (π.prod ν.toMeasure)) :
    Integrable (fun x : Ω × SpinConfiguration 2 => Grid.centered ν (X x.1) x.2)
      (π.prod ν.toMeasure) :=
  hx.sub (hx.integral_prod_left.comp_fst ν.toMeasure)

theorem center_average
    (hx : Integrable (fun x : Ω × SpinConfiguration 2 => X x.1 x.2) (π.prod ν.toMeasure))
    (hy : Integrable (fun x : Ω × SpinConfiguration 2 => Y x.1 x.2) (π.prod ν.toMeasure)) :
    (∫ σ, |(∫ ω, Grid.centered ν (X ω) σ ∂π) -
      ∫ ω, Grid.centered ν (Y ω) σ ∂π| ∂ν.toMeasure) ≤
      2 * ∫ ω, ∫ σ, |Y ω σ - X ω σ| ∂ν.toMeasure ∂π := by
  have hi := center_integrable (X := X) hx
  have hj := center_integrable (X := Y) hy
  have hd := (hi.sub hj).abs
  refine (integral_mono_ae (hi.integral_prod_right.sub hj.integral_prod_right).abs
    hd.integral_prod_right ?_).trans ?_
  · filter_upwards [hi.prod_left_ae,hj.prod_left_ae] with σ hs ht
    simp only [Pi.sub_apply]
    rw [← integral_sub hs ht]
    exact abs_integral_le_integral_abs
  rw [← integral_prod_symm _ hd,integral_prod _ hd,← integral_const_mul]
  refine integral_mono_ae hd.integral_prod_left
    ((hy.sub hx).abs.integral_prod_left.const_mul 2) ?_
  filter_upwards [hx.prod_right_ae,hy.prod_right_ae] with ω hs ht
  exact center_dist hs ht

theorem plan_integrable {P : Grid.Plan} {a B D M : ℝ} {r : ℕ}
    (h : P.Valid ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (p : Part) :
    Integrable (fun x : P.Ω × SpinConfiguration 2 => Grid.root ν M p (P.data x.1) x.2)
      (P.law.toMeasure.prod ν.toMeasure) := by
  obtain ⟨L,hL⟩ := h.bounded
  refine Integrable.of_bound (h.measurable.root ν p).aestronglyMeasurable
    (Grid.cost a B M P.I (L ^ 12)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (h.regular x.1).root_le ha hB hM (hL x.1) p x.2

end Trim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
