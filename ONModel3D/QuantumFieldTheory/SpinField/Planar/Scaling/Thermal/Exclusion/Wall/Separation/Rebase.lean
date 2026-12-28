module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Fraction

/-! Change from a larger redraw to a smaller redraw. Both the new
reference and the target have finite density approximations over the
old reference. The small discarded mass is paid by one direction of
uniform absolute continuity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ} {t : ℝ}
  {h : Realizes ν S p u Q}
  {I : Type*} {g : Sheet h l j t I} {B D L : ι → Set Site}
  {ρ η ζ : ι → Measure Spin} {X Y m n : ι → Reading} {a b : ℝ}

private theorem drop_le {μ : Measure Spin} [IsFiniteMeasure μ]
    {U Z : Reading} (hu : Valid U) (hz : Valid Z) :
    |(∫ σ, Z σ ∂μ) - ∫ σ, (1 - U σ) * Z σ ∂μ| ≤ ∫ σ, U σ ∂μ := by
  rw [← integral_sub (hz.int μ) ((hu.complement.mul hz).int μ)]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono ((hz.int μ).sub ((hu.complement.mul hz).int μ)).abs
    (hu.int μ) fun σ => ?_
  change |Z σ - (1 - U σ) * Z σ| ≤ U σ
  rw [sub_mul,one_mul,sub_sub_cancel,abs_of_nonneg (mul_nonneg (hu.2 σ).1 (hz.2 σ).1)]
  exact mul_le_of_le_one_right (hu.2 σ).1 (hz.2 σ).2

private theorem fraction_valid {W : Reading} (hw : Valid W) (ha : 0 < a) (hb : 0 < b) :
    Valid (fun σ => discarded a b (W σ)) :=
  ⟨measurable_const.div (measurable_const.add
    (measurable_const.mul (measurable_const.max hw.1))),fun _ => discarded_bound ha hb _⟩

theorem StepDensity.rebase [∀ i, IsProbabilityMeasure (ρ i)] [∀ i, IsFiniteMeasure (η i)]
    (ht : StepDensity h l j g B D ρ η) (hr : StepDensity h l j g B D ρ ζ)
    (hd : Dominates l D ζ η) : StepDensity h l j g B D ζ η := by
  intro ε hε
  have he : 0 < ε/3 := by positivity
  obtain ⟨τ,hτ,hh⟩ := hd _ he
  let a := τ/2
  have ha : 0 < a := half_pos hτ
  obtain ⟨C,hc,m,hm,h₁⟩ := ht _ he
  have hp := div_pos hc ha
  obtain ⟨b,hb,n,hn,h₂⟩ := hr _ (lt_min ha (div_pos he hp))
  let U := fun i σ => discarded a b (n i σ)
  have hu : Piecewise h l j g B U := hn.discard ha hb
  refine ⟨_,hp,_,hm.mul hu,?_⟩
  filter_upwards [hh,h₁,h₂] with i hi hm' hn'
  have hv : Valid (U i) := fraction_valid hn'.1 ha hb
  have hs : DependsOn (U i) (D i) :=
    fun _ _ h => congrArg (discarded a b) (hn'.2.1 h)
  have hv' := hm'.1.mul hv
  have hs' : DependsOn (fun σ => m i σ * U i σ) (D i) :=
    fun _ _ h => congrArg₂ (· * ·) (hm'.2.1 h) (hs h)
  have hh' : (∫ σ, U i σ ∂η i) < ε/3 := by
    apply hi _ hv hs
    have ha' := (abs_lt.mp (hn'.2.2 (U i) hv hs)).2.trans_le (min_le_left ..)
    have hb' := discarded_small (μ := ρ i) (U := U i) ha hb hn'.1 hv (fun _ => rfl)
    have ht' : 2*a = τ := by unfold a; ring
    linarith only [ha',hb',ht']
  refine ⟨hv',hs',fun X hx hx' => ?_⟩
  have hX := hm'.2.2 _ (hv.complement.mul hx) fun _ _ h =>
    congrArg₂ (· * ·) (congrArg (1 - ·) (hs h)) (hx' h)
  have hY := hn'.2.2 _ (hv'.mul hx) fun _ _ h => congrArg₂ (· * ·) (hs' h) (hx' h)
  have hZ := (drop_le (μ := η i) hv hx).trans_lt hh'
  rw [discarded_change ha hb hn'.1 (fun _ => rfl) _ _] at hX
  have hk := (lt_div_iff₀' hp).mp (hY.trans_le (min_le_right ..))
  rw [← abs_of_pos hp,← abs_mul,mul_sub] at hk
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hZ
    ((abs_sub_le _ _ _).trans_lt (add_lt_add hX (by rwa [abs_sub_comm] : _ < ε/3)))).trans_eq
      (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
