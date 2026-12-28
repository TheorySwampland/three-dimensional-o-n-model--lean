module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Approximation

/-! The scalar coefficient in an inner-wall residual does not have
to be identified in advance. Using the constant outer test recovers
the marginal up to the same error and the mass defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (prediction)
open Wall (Observable Pair rim vacuum)

variable {p : Pair} {s : ℕ} {b : FunctionOnSpins} {δ η ε : ℝ}

def remainder (p : Pair) (f : Observable) (c : ℝ) : Observable :=
  p.front * f - c • p.X

theorem remainder_depends (hs : neighborhood p.A ⊆ box s)
    (f : Observable) (hf : Test (rim p.A : Set Site) f) (c : ℝ) :
    DependsOn (remainder p f c) (box s : Set Site) := by
  have h₁ : (rim p.A : Set Site) ⊆ box s := Finset.coe_subset.mpr (Finset.sdiff_subset.trans hs)
  have h₂ : (p.A : Set Site) ⊆ box s :=
    Finset.coe_subset.mpr ((subset_neighborhood p.A).trans hs)
  intro σ τ he
  exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (p.front_depends.mono h₁ he) (hf.depends.mono h₁ he))
    (congrArg (c * ·) (p.near.mono h₂ he))

theorem remainder_integral (f : Observable) (c : ℝ) (hb : Test (rim p.D : Set Site) b) :
    (∫ σ, remainder p f c σ * (p.back σ * b σ) ∂vacuum) =
      value p (⇑f*b) - c * value p b := by
  let B := p.back * b
  have hi := hb.back_integrable (p := p)
  have hu (F : Observable) : Integrable (⇑F * B) vacuum :=
    hi.bdd_mul F.continuous.aestronglyMeasurable (.of_forall F.norm_coe_le_norm)
  have ha : (p.D : Set Site)ᶜ ⊆ (p.A : Set Site)ᶜ := Set.compl_subset_compl.mpr
    (Finset.coe_subset.mpr ((subset_neighborhood p.A).trans p.nested))
  have he := Wall.pull p.X (p.back_measurable.mul hb.measurable)
    ((hb.back_depends (p := p)).mono ha) hi
  calc
    _ = ∫ σ, ((p.front * f) σ * B σ - c * (p.X σ * B σ)) ∂vacuum := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change (p.front σ * f σ - c * p.X σ) * B σ =
        p.front σ * f σ * B σ - c * (p.X σ * B σ)
      ring
    _ = _ := by
      erw [integral_sub (hu (p.front * f)) ((hu p.X).const_mul c),integral_const_mul]
      change (∫ σ, (p.front * f) σ * B σ ∂vacuum) -
        c * (∫ σ, p.X σ * (p.back σ * b σ) ∂vacuum) = _
      erw [he]
      congr 1
      · refine integral_congr_ae (.of_forall fun σ => ?_)
        change p.front σ * f σ * (p.back σ * b σ) =
          p.front σ * p.back σ * (f σ * b σ)
        ring
      · refine congrArg (c * ·) (integral_congr_ae (.of_forall fun σ => ?_))
        change p.front σ * (p.back σ * b σ) = p.front σ * p.back σ * b σ
        ring

private theorem margin {c x y z m : ℝ} (hc : c ∈ Set.Icc (0:ℝ) 1)
    (h : |z - c * y| ≤ δ) (hx : |x - c * m| ≤ δ) (hy : 0 ≤ y) (hy' : y ≤ m)
    (hη : 0 ≤ η) (hl : 1 - η ≤ m) (hu : m ≤ 2) :
    z ≤ x * y + (3 * δ + 2 * η) := by
  have hδ := (abs_nonneg _).trans h
  have hc' : c ≤ x + (δ + η) := by
    linarith only [(abs_le.mp hx).1, mul_le_mul_of_nonneg_left hl hc.1,
      mul_le_of_le_one_right hη hc.2]
  linarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hc' hy,
    mul_le_mul_of_nonneg_left (hy'.trans hu) (add_nonneg hδ hη)]

theorem bound_of_coefficient (hη : 0 ≤ η)
    (hl : 1 - η ≤ (source p).real Set.univ) (hu : (source p).real Set.univ ≤ 2)
    (h : ∀ f : Observable, Test (rim p.A : Set Site) f →
      ∃ c ∈ Set.Icc (0:ℝ) 1, ∀ b, Test (rim p.D : Set Site) b →
      |value p (⇑f*b) - c * value p b| ≤ δ) :
    Bound p (3 * δ + 2 * η) := by
  refine bound_of_continuous fun f hf b hb => ?_
  obtain ⟨c,hc,hh⟩ := h f hf
  have hi := hh _ (Test.one _)
  rw [value_one] at hi
  change |value p (⇑f * (1:FunctionOnSpins)) - _| ≤ δ at hi
  rw [mul_one] at hi
  exact margin hc (hh b hb) hi (hb.nonneg p) (hb.le_mass p) hη hl hu

/-- A free cube suffices for the residual. Neither the coefficient
nor the inner test has to be independent of the lattice index. -/
def Residual (p : Pair) (s : ℕ) (δ : ℝ) : Prop :=
  ∀ f : Observable, Test (rim p.A : Set Site) f →
    ∃ c ∈ Set.Icc (0:ℝ) 1, prediction (remainder p f c) s * price p s ≤ δ

theorem Bound.increase (h : Bound p δ) (hle : δ ≤ ε) : Bound p ε :=
  fun a b ha hb => (h a b ha hb).trans (add_le_add_right hle _)

theorem bound_of_residual (ht : Current.BoundedTwist) :
    ∃ C > (0:ℝ), ∀ {s : ℕ} {p : Pair} {δ η ε : ℝ}, 1 ≤ s →
      neighborhood p.A ⊆ box s → box (8*s) ⊆ p.D →
      0 ≤ η → 1 - η ≤ (source p).real Set.univ → (source p).real Set.univ ≤ 2 →
      Residual p s δ → C * δ + 2 * η ≤ ε → Bound p ε := by
  obtain ⟨C,hC,h⟩ := dual ht
  refine ⟨3 * C,by positivity,?_⟩
  intro s p δ η ε hs ha hd hη hl hu hr he
  refine (bound_of_coefficient (δ := C * δ) hη hl hu ?_).increase (by linarith only [he])
  intro f hf
  obtain ⟨c,hc,hh⟩ := hr f hf
  refine ⟨c,hc,fun b hb => ?_⟩
  rw [← remainder_integral f c hb]
  exact (h hs hd _ (remainder_depends ha f hf c) b hb).trans
    ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left hh hC.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
