module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Mean

/-! A finite group of local tests can be observed as one test on the
union of their supports. Its moment is bounded by the product of
fixed higher moments of the participating tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion
open Meet.Restart.Layer (unitTest)
open LocalTest (regular times regular_moment)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {r : ℕ} {K : Channel (width r) A}
    {hk : K.push q = q} (e : Estimates hk)

def product (g : List (regular hk)) : regular hk := g.foldr times (unitTest e)

private theorem moment_mono {p P : ℕ} (h : p ≤ P) (f : regular hk) :
    moment p f ≤ moment P f := by
  rw [moment,moment,← toReal_eLpNorm,← toReal_eLpNorm]
  exact ENNReal.toReal_mono (regular_moment f P).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast h))

private theorem moment_unit {p : ℕ} (hp : 0 < p) : moment p (unitTest e) = 1 := by
  have h : ⇑(Hilbert.tests q).one =ᵐ[q.toMeasure] (fun _ => (1:ℝ)) := by
    simpa only [Set.indicator_univ] using!
      @indicatorConstLp_coeFn _ _ _ 2 q.toMeasure _ _
        MeasurableSet.univ (measure_ne_top _ _) (1:ℝ)
  change lpNorm (⇑(Hilbert.tests q).one) p q.toMeasure = 1
  rw [← toReal_eLpNorm,eLpNorm_congr_ae h,toReal_eLpNorm,
    lpNorm_const (by exact_mod_cast hp.ne') (MeasureTheory.IsProbabilityMeasure.ne_zero q.toMeasure)]
  simp [Measure.real]

theorem product_supported {V : Finset Site} (g : List (regular hk))
    (hg : ∀ f ∈ g, Supported V f) : Supported V (product e g) := by
  induction g with
  | nil => exact Supported.one e V
  | cons f g ih =>
    exact (hg f (List.mem_cons_self ..)).times (ih fun u hu => hg u (List.mem_cons_of_mem f hu))

theorem product_moment (g : List (regular hk)) {p P : ℕ} (hp : 0 < p)
    (hP : 2^g.length * p ≤ P) :
    moment p (product e g) ≤ (g.map fun f => moment P f).prod := by
  induction g generalizing p with
  | nil => simpa [product] using (moment_unit e hp).le
  | cons f g ih =>
    have h₂ : 2^g.length*(2*p) ≤ P := by
      simpa only [List.length_cons,pow_succ,mul_assoc] using hP
    have hf : 2*p ≤ P :=
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by decide))).trans h₂
    exact (moment_product p f (product e g)).trans
      (mul_le_mul (moment_mono hf f) (ih (by omega) h₂) (moment_nonneg ..) (moment_nonneg ..))

theorem product_moderate {S : Type*} (s : List S) (g : S → ℕ → regular hk)
    (hg : ∀ i ∈ s, Moderate (g i)) :
    Moderate (fun n => product e (s.map fun i => g i n)) := by
  induction s with
  | nil => exact Moderate.const _
  | cons i s ih =>
    exact (hg i (List.mem_cons_self ..)).product
      (ih fun j hj => hg j (List.mem_cons_of_mem i hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
