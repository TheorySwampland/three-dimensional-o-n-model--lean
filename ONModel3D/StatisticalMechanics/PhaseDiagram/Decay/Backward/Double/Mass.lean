module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Free
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Reflected

/-! The masses of combinations of double labels and of squares of smoothed labels, read as
integrals against the far legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open MeasureTheory Finset
open Duration (Window window unit window_unit)
open Ratio.Trace (slide)
open Decay.Graph.State (mass)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}

theorem continuous_charged (B : Finset Site) (α β : Site → ℂ) (φ : Window) :
    Continuous (charged (N := N) i j B α β φ) :=
  continuous_finsetSum _ fun x _ =>
    (continuous_const.mul ((continuous_site x).pow 2)).add
      (continuous_const.mul ((Duration.continuous_window i j _).pow 2))

theorem pairing_add (W : Window) (d : ℕ) {F G : SpinConfiguration N → ℂ} (hF : Continuous F)
    (hG : Continuous G) :
    pairing i j ν W d (fun σ => F σ + G σ) = pairing i j ν W d F + pairing i j ν W d G := by
  have h := pairing_sum (i := i) (j := j) (ν := ν) (Finset.univ : Finset (Fin 2))
    (F := fun t σ => if t = 0 then F σ else G σ) (fun t _ => by
      by_cases ht : t = 0
      · simp only [ht, ite_true]; exact hF
      · simp only [ht, ite_false]; exact hG) W d
  simpa [Fin.sum_univ_two] using h

theorem mass_double (W : Window) (f : Window) :
    mass i j ν W {f, f} = pairing i j ν W 2 fun σ => window i j f σ ^ 2 := by
  rw [mass_eq]
  simp [sq]

theorem mass_four (W : Window) (f g : Window) :
    mass i j ν W {f, f, g, g} = pairing i j ν W 4 fun σ => window i j f σ ^ 2 * window i j g σ ^ 2 := by
  rw [mass_eq]
  simp only [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  congr 1
  funext σ
  ring

/-- The two far legs of a combination. -/
theorem pairing_charged (W : Window) (B : Finset Site) (α β : Site → ℝ) (φ : Window) :
    pairing i j ν W 2 (charged i j B (fun x => (α x : ℂ)) (fun x => (β x : ℂ)) φ) =
      ∑ x ∈ B, (α x * mass i j ν W {unit x, unit x} +
        β x * mass i j ν W {slide x φ, slide x φ}) := by
  have hc (x : Site) : Continuous fun σ : SpinConfiguration N => coord i j (σ x) ^ 2 :=
    (continuous_site x).pow 2
  have hw (x : Site) : Continuous fun σ : SpinConfiguration N => window i j (slide x φ) σ ^ 2 :=
    (Duration.continuous_window i j _).pow 2
  have he : charged i j B (fun x => (α x : ℂ)) (fun x => (β x : ℂ)) φ = fun σ => ∑ x ∈ B,
      ((α x : ℂ) * coord i j (σ x) ^ 2 + (β x : ℂ) * window i j (slide x φ) σ ^ 2) := rfl
  rw [he, pairing_sum B (F := fun x σ => (α x : ℂ) * coord i j (σ x) ^ 2 +
    (β x : ℂ) * window i j (slide x φ) σ ^ 2) fun x _ =>
    (continuous_const.mul (hc x)).add (continuous_const.mul (hw x))]
  refine sum_congr rfl fun x _ => ?_
  rw [pairing_add (F := fun σ => (α x : ℂ) * coord i j (σ x) ^ 2)
    (G := fun σ => (β x : ℂ) * window i j (slide x φ) σ ^ 2) W 2
    (continuous_const.mul (hc x)) (continuous_const.mul (hw x)),
    pairing_const_mul, pairing_const_mul, mass_double, mass_double]
  simp only [window_unit]

/-- Four far legs of two double labels. -/
theorem pairing_charged_double (W : Window) (B : Finset Site) (α α' : Site → ℝ) (φ : Window) :
    pairing i j ν W 4 (fun σ => charged i j B (fun x => (α x : ℂ)) 0 φ σ *
      charged i j B (fun x => (α' x : ℂ)) 0 φ σ) =
      ∑ x ∈ B, ∑ x' ∈ B, α x * α' x' * mass i j ν W {unit x, unit x, unit x', unit x'} := by
  have hc (x x' : Site) : Continuous fun σ : SpinConfiguration N =>
      coord i j (σ x) ^ 2 * coord i j (σ x') ^ 2 :=
    ((continuous_site x).pow 2).mul ((continuous_site x').pow 2)
  have he (σ : SpinConfiguration N) : charged i j B (fun x => (α x : ℂ)) 0 φ σ *
      charged i j B (fun x => (α' x : ℂ)) 0 φ σ = ∑ x ∈ B, ∑ x' ∈ B,
        (((α x * α' x' : ℝ)) : ℂ) * (coord i j (σ x) ^ 2 * coord i j (σ x') ^ 2) := by
    simp only [charged, Pi.zero_apply, zero_mul, add_zero, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    push_cast
    ring
  simp only [he]
  rw [pairing_sum B (F := fun x σ => ∑ x' ∈ B,
    (((α x * α' x' : ℝ)) : ℂ) * (coord i j (σ x) ^ 2 * coord i j (σ x') ^ 2))
    fun x _ => continuous_finsetSum _ fun x' _ => continuous_const.mul (hc x x')]
  refine sum_congr rfl fun x _ => ?_
  rw [pairing_sum B (F := fun x' σ =>
    (((α x * α' x' : ℝ)) : ℂ) * (coord i j (σ x) ^ 2 * coord i j (σ x') ^ 2))
    fun x' _ => continuous_const.mul (hc x x')]
  refine sum_congr rfl fun x' _ => ?_
  rw [pairing_const_mul, mass_four]
  simp only [window_unit]

/-- Four far legs of a double label and the square of a smoothed label. -/
theorem pairing_charged_mixed (W : Window) (B : Finset Site) (α β : Site → ℝ) (φ : Window) :
    pairing i j ν W 4 (fun σ => charged i j B (fun x => (α x : ℂ)) 0 φ σ *
      charged i j B 0 (fun x => (β x : ℂ)) φ σ) =
      ∑ x ∈ B, ∑ x' ∈ B, α x * β x' * mass i j ν W {unit x, unit x, slide x' φ, slide x' φ} := by
  have hc (x x' : Site) : Continuous fun σ : SpinConfiguration N =>
      coord i j (σ x) ^ 2 * window i j (slide x' φ) σ ^ 2 :=
    ((continuous_site x).pow 2).mul ((Duration.continuous_window i j _).pow 2)
  have he (σ : SpinConfiguration N) : charged i j B (fun x => (α x : ℂ)) 0 φ σ *
      charged i j B 0 (fun x => (β x : ℂ)) φ σ = ∑ x ∈ B, ∑ x' ∈ B,
        (((α x * β x' : ℝ)) : ℂ) * (coord i j (σ x) ^ 2 * window i j (slide x' φ) σ ^ 2) := by
    simp only [charged, Pi.zero_apply, zero_mul, add_zero, zero_add, sum_mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun x' _ => ?_
    push_cast
    ring
  simp only [he]
  rw [pairing_sum B (F := fun x σ => ∑ x' ∈ B,
    (((α x * β x' : ℝ)) : ℂ) * (coord i j (σ x) ^ 2 * window i j (slide x' φ) σ ^ 2))
    fun x _ => continuous_finsetSum _ fun x' _ => continuous_const.mul (hc x x')]
  refine sum_congr rfl fun x _ => ?_
  rw [pairing_sum B (F := fun x' σ =>
    (((α x * β x' : ℝ)) : ℂ) * (coord i j (σ x) ^ 2 * window i j (slide x' φ) σ ^ 2))
    fun x' _ => continuous_const.mul (hc x x')]
  refine sum_congr rfl fun x' _ => ?_
  rw [pairing_const_mul, mass_four]
  simp only [window_unit]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
