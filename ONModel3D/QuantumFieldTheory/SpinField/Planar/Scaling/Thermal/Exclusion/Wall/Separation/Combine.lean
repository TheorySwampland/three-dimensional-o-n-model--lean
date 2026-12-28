module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Blend

/-! Finite positive sums of laws with approximable density.
The magnetic scores and reports need not coincide across laws. -/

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

namespace StepDensity

theorem zero : StepDensity h l j g B D ρ (fun _ => 0) := by
  intro δ hd
  refine ⟨1,one_pos,_,Piecewise.zero,.of_forall fun i =>
    ⟨⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩,fun _ _ _ => rfl,?_⟩⟩
  intro X _ _
  simpa using hd

theorem weight (ht : StepDensity h l j g B D ρ η) {w : ENNReal} (hw : 0 < w.toReal) :
    StepDensity h l j g B D ρ (fun i => w • η i) := by
  intro δ hd
  obtain ⟨C,hc,m,hm,he⟩ := ht _ (div_pos hd hw)
  refine ⟨_,mul_pos hw hc,m,hm,?_⟩
  filter_upwards [he] with i hi
  refine ⟨hi.1,hi.2.1,fun X hx hs => ?_⟩
  rw [integral_smul_measure,smul_eq_mul,mul_assoc,← mul_sub,abs_mul,abs_of_pos hw]
  exact (lt_div_iff₀' hw).mp (hi.2.2 X hx hs)

variable [∀ i, IsFiniteMeasure (ρ i)]

theorem add [∀ i, IsFiniteMeasure (η i)] [∀ i, IsFiniteMeasure (ζ i)]
    (hm : StepDensity h l j g B D ρ η) (hn : StepDensity h l j g B D ρ ζ) :
    StepDensity h l j g B D ρ (fun i => η i + ζ i) := by
  intro δ hd
  obtain ⟨a,ha,m,hm,he⟩ := hm _ (half_pos hd)
  obtain ⟨b,hb,n,hn,hf⟩ := hn _ (half_pos hd)
  refine ⟨_,add_pos ha hb,_,hm.blend hn ha hb,?_⟩
  filter_upwards [he,hf] with i hi hj
  refine ⟨⟨((measurable_const.mul hi.1.1).add (measurable_const.mul hj.1.1)).div_const _,
    fun σ => ?_⟩,fun σ τ hs => ?_,fun X hx hs => ?_⟩
  · have hx := hi.1.2 σ
    have hy := hj.1.2 σ
    exact ⟨div_nonneg (add_nonneg (mul_nonneg ha.le hx.1) (mul_nonneg hb.le hy.1))
      (add_pos ha hb).le,(div_le_one (add_pos ha hb)).mpr
      (add_le_add (mul_le_of_le_one_right ha.le hx.2) (mul_le_of_le_one_right hb.le hy.2))⟩
  · simp only [hi.2.1 hs,hj.2.1 hs]
  have hu := ((hi.1.mul hx).int (ρ i)).const_mul a
  have hv := ((hj.1.mul hx).int (ρ i)).const_mul b
  have ht : (a+b) * (∫ σ, (a*m i σ+b*n i σ)/(a+b)*X σ ∂ρ i) =
      a*(∫ σ, m i σ * X σ ∂ρ i) + b*(∫ σ, n i σ * X σ ∂ρ i) := by
    rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add' hu hv]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Pi.add_apply]
    rw [← mul_assoc,mul_div_cancel₀ _ (add_pos ha hb).ne',add_mul,mul_assoc,mul_assoc]
  rw [integral_add_measure (hx.int _) (hx.int _),ht,add_sub_add_comm]
  exact (abs_add_le ..).trans_lt ((add_lt_add (hi.2.2 X hx hs)
    (hj.2.2 X hx hs)).trans_eq (add_halves δ))

theorem sum {Γ : Type*} {V : Γ → ι → Measure Spin} [∀ k i, IsFiniteMeasure (V k i)]
    (hv : ∀ k, StepDensity h l j g B D ρ (V k)) (s : Finset Γ) :
    StepDensity h l j g B D ρ (fun i => ∑ k ∈ s, V k i) := by
  induction s using Finset.cons_induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (zero (h := h) (l := l) (j := j) (g := g) (B := B) (D := D) (ρ := ρ))
  | cons k s hk ih =>
    simp only [Finset.sum_cons]
    exact (hv k).add ih

end StepDensity
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
