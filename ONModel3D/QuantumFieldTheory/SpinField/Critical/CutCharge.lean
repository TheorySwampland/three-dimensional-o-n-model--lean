module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ChargeEstimate

/-! Four point sources with signs +,+,−,− in the cut estimate.
The two negative charges remain independently adjustable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory StatisticalMechanics.PhaseDiagram
open Charge (coord continuous_coord source axisSum integral_axisSum_mul)
open AngularCharge (Term Series torus_prod_le_exp)
open scoped ComplexOrder ComplexConjugate

variable {N : ℕ+} {T : Type} {i j : Fin N}

def fourCharge (i j : Fin N) (x y a b : T) (η : T → Spin N) : ℂ :=
  coord i j (η x) * coord i j (η y) * conj (coord i j (η a)) * conj (coord i j (η b))

theorem continuous_fourCharge (i j : Fin N) (x y a b : T) :
    Continuous (fourCharge i j x y a b) := by
  have hc (z : T) : Continuous fun η : T → Spin N => coord i j (η z) :=
    (continuous_coord i j).comp (continuous_apply z)
  exact (((hc x).mul (hc y)).mul (Complex.continuous_conj.comp (hc a))).mul
    (Complex.continuous_conj.comp (hc b))

def twoSources [DecidableEq T] (a b : T) (s t : ℝ) (u : T) : ℝ :=
  (if u = a then s else 0) + (if u = b then t else 0)

theorem twoSources_nonneg [DecidableEq T] (a b : T) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    0 ≤ twoSources a b s t := by
  intro u
  unfold twoSources
  split_ifs <;> positivity

variable [Fintype T]

theorem source_two [DecidableEq T] (i j : Fin N) (a b : T) (s t : ℝ) (η : T → Spin N) :
    source i j (twoSources a b s t) η =
      (s:ℂ) * coord i j (η a) + (t:ℂ) * coord i j (η b) := by
  simp [source,twoSources,apply_ite Complex.ofReal,add_mul,ite_mul,Finset.sum_add_distrib]

theorem axisSum_two [DecidableEq T] (i : Fin N) (a b : T) (s t : ℝ) (η : T → Spin N) :
    axisSum i (twoSources a b s t) η = s * (η a).val i + t * (η b).val i := by
  simp [axisSum,twoSources,add_mul,ite_mul,Finset.sum_add_distrib]

def axisPair (ρ : ProbabilityMeasure (T → Spin N)) (i : Fin N) (x y : T) : ℝ :=
  ∫ η, (η x).val i * (η y).val i ∂ρ.toMeasure

theorem integral_two_sources [DecidableEq T] (ρ : ProbabilityMeasure (T → Spin N))
    (i : Fin N) (x y a b : T) (s t : ℝ) :
    (∫ η, axisSum i (twoSources x y 1 1) η * axisSum i (twoSources a b s t) η ∂ρ.toMeasure) =
      s * (axisPair ρ i a x + axisPair ρ i a y) +
        t * (axisPair ρ i b x + axisPair ρ i b y) := by
  have hi (c d : T) : Integrable
      (fun η : T → Spin N => (η c).val i * (η d).val i) ρ.toMeasure := by
    have hc (z : T) : Continuous fun η : T → Spin N => (η z).val i :=
      (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply z))
    exact ((hc c).mul (hc d)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (η : T → Spin N) :
      axisSum i (twoSources x y 1 1) η * axisSum i (twoSources a b s t) η =
        s * ((η a).val i * (η x).val i + (η a).val i * (η y).val i) +
        t * ((η b).val i * (η x).val i + (η b).val i * (η y).val i) := by
    rw [axisSum_two,axisSum_two]
    ring
  simp only [he]
  have hc (c : T) (u : ℝ) : Integrable (fun η : T → Spin N => u *
      ((η c).val i * (η x).val i + (η c).val i * (η y).val i)) ρ.toMeasure :=
    ((hi c x).add (hi c y)).const_mul _
  rw [integral_add (hc a s) (hc b t),integral_const_mul,integral_const_mul,
    integral_add (hi a x) (hi a y),integral_add (hi b x) (hi b y)]
  rfl

variable [AddCommGroup T] {β : ℝ} {π : Site →+ T}

theorem fourCharge_weighted (h : i ≠ j) (hb : 0 ≤ β)
    (hp : Charge.HasPairBound (torusLaw N β π) i j)
    (x y a b : T) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    let G := axisPair (torusLaw N β π) i
    (s*t) * (∫ η, (fourCharge i j x y a b η).re ∂(torusLaw N β π).toMeasure) ≤
      Real.exp (2 * (s*(G a x + G a y) + t*(G b x + G b y))) := by
  classical
  intro G
  let f : Fin 4 → (T → Spin N) → ℂ := ![fun η => coord i j (η x),
    fun η => coord i j (η y),fun η => (s:ℂ)*conj (coord i j (η a)),
    fun η => (t:ℂ)*conj (coord i j (η b))]
  have hf (k : Fin 4) : Series h (f k) := by
    fin_cases k
    · exact (Term.positive h x).series
    · exact (Term.positive h y).series
    · exact (Term.positive h a).conjugate.series.scale hs
    · exact (Term.positive h b).conjugate.series.scale ht
  have hsum (η) : ∑ k, f k η = source i j (twoSources x y 1 1) η +
      conj (source i j (twoSources a b s t) η) := by
    rw [source_two,source_two,map_add,map_mul,map_mul,Fin.sum_univ_four]
    simp [f,add_assoc]
  have hprod (η) : ∏ k, f k η = (↑(s*t) : ℂ) * fourCharge i j x y a b η := by
    rw [Fin.prod_univ_four]
    simp [f,fourCharge]
    ring
  have hi := (continuous_fourCharge i j x y a b).integrable_of_hasCompactSupport
    (μ := (torusLaw N β π).toMeasure) (.of_compactSpace _)
  have he := (Complex.le_def.mp (torus_prod_le_exp hb π f hf)).1
  simp only [hprod,hsum,integral_const_mul,Complex.re_ofReal_mul] at he
  have hr := hp _ _ (twoSources_nonneg x y zero_le_one zero_le_one) (twoSources_nonneg a b hs ht)
  rw [← integral_axisSum_mul,integral_two_sources] at hr
  exact (congrArg (fun z => s*t*z) (Complex.reCLM.integral_comp_comm hi)).le.trans
    (he.trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end
