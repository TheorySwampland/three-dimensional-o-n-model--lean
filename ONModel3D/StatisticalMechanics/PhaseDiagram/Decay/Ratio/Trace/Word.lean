module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Model
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.Algebra.MvPolynomial.Supported
public import Mathlib.RingTheory.MvPolynomial.Basic

/-! Words in the coordinates of the spins and their conjugates, and the linear
reading of a word by a table of one-sided integrals, plateau/seamfield.md. A
record of a seam is known through its table on the monomials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace

open MvPolynomial MeasureTheory
open Duration (Window window two)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open scoped ComplexConjugate

variable {N : ℕ+}

/-- Real polynomials in `z x`, the letter `(x, false)`, and its conjugate `(x, true)`. -/
abbrev Word := MvPolynomial (Site × Bool) ℝ

/-- The one-sided integrals of the monomials for one record of a seam. -/
abbrev Table := ((Site × Bool) →₀ ℕ) → ℝ

/-- The spin variable of a letter. -/
def letter (i j : Fin N) (σ : SpinConfiguration N) (l : Site × Bool) : ℂ :=
  if l.2 then conj (coord i j (σ l.1)) else coord i j (σ l.1)

/-- The observable of a word. -/
def observe (i j : Fin N) (σ : SpinConfiguration N) : Word →ₐ[ℝ] ℂ := aeval (letter i j σ)

/-- The linear extension of a table to all words. -/
def read (A : Table) : Word →ₗ[ℝ] ℝ := (basisMonomials (Site × Bool) ℝ).constr ℝ A

theorem read_monomial (A : Table) (m : (Site × Bool) →₀ ℕ) : read A (monomial m 1) = A m := by
  have := (basisMonomials (Site × Bool) ℝ).constr_basis ℝ A m
  rwa [coe_basisMonomials] at this

theorem read_eq (A : Table) (W : Word) : read A W = ∑ m ∈ W.support, W.coeff m * A m := by
  conv_lhs => rw [W.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_one (W.coeff m), ← smul_eq_mul, ← smul_monomial, map_smul, read_monomial, smul_eq_mul,
    smul_eq_mul, mul_one]

theorem measurable_read (W : Word) : Measurable fun A : Table => read A W := by
  simp only [read_eq]
  exact Finset.measurable_fun_sum _ fun m _ => (measurable_pi_apply m).const_mul _

theorem read_C_mul (A : Table) (c : ℝ) (W : Word) : read A (C c * W) = c * read A W := by
  rw [C_mul', map_smul, smul_eq_mul]

/-- A positive window. -/
def leg (w : Window) : Word := w.sum fun x a => C a * X (x, false)

/-- A negative window. -/
def anti (w : Window) : Word := w.sum fun x a => C a * X (x, true)

/-- The translate of a word. -/
def move (a : Site) : Word →ₐ[ℝ] Word := rename fun l => (l.1 + a, l.2)

/-- The translate of a window. -/
def slide (a : Site) (w : Window) : Window := w.mapDomain (· + a)

theorem leg_add (f g : Window) : leg (f + g) = leg f + leg g :=
  Finsupp.sum_add_index' (by simp) fun x a b => by rw [C_add, add_mul]

theorem anti_add (f g : Window) : anti (f + g) = anti f + anti g :=
  Finsupp.sum_add_index' (by simp) fun x a b => by rw [C_add, add_mul]

theorem leg_smul (c : ℝ) (f : Window) : leg (c • f) = C c * leg f := by
  rw [leg, Finsupp.sum_smul_index' (by simp), leg, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun x _ => by rw [smul_eq_mul, C_mul, mul_assoc]

theorem anti_smul (c : ℝ) (f : Window) : anti (c • f) = C c * anti f := by
  rw [anti, Finsupp.sum_smul_index' (by simp), anti, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun x _ => by rw [smul_eq_mul, C_mul, mul_assoc]

/-- The windows as linear maps. -/
def legMap : Window →ₗ[ℝ] Word where
  toFun := leg
  map_add' := leg_add
  map_smul' c f := by rw [leg_smul, RingHom.id_apply, C_mul']

def antiMap : Window →ₗ[ℝ] Word where
  toFun := anti
  map_add' := anti_add
  map_smul' c f := by rw [anti_smul, RingHom.id_apply, C_mul']

theorem anti_sum (s : Finset ℕ) (a : ℕ → ℝ) (d : ℕ → Window) :
    anti (∑ t ∈ s, a t • d t) = ∑ t ∈ s, C (a t) * anti (d t) := by
  change antiMap _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => anti_smul _ _

theorem leg_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (d : ι → Window) :
    leg (∑ t ∈ s, a t • d t) = ∑ t ∈ s, C (a t) * leg (d t) := by
  change legMap _ = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => leg_smul _ _

theorem move_leg (a : Site) (w : Window) : move a (leg w) = leg (slide a w) := by
  rw [leg, slide, leg, Finsupp.sum_mapDomain_index (by simp) fun x a b => by rw [C_add, add_mul],
    Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [move]

theorem move_anti (a : Site) (w : Window) : move a (anti w) = anti (slide a w) := by
  rw [anti, slide, anti, Finsupp.sum_mapDomain_index (by simp) fun x a b => by rw [C_add, add_mul],
    Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [move]

theorem move_C (a : Site) (c : ℝ) : move a (C c) = C c := rename_C _ _

variable (i j : Fin N)

theorem observe_leg (w : Window) (σ : SpinConfiguration N) :
    observe i j σ (leg w) = window i j w σ := by
  rw [leg, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [observe, letter]

theorem observe_anti (w : Window) (σ : SpinConfiguration N) :
    observe i j σ (anti w) = conj (window i j w σ) := by
  rw [anti, Finsupp.sum, map_sum, window, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => by simp [observe, letter]

theorem observe_C (c : ℝ) (σ : SpinConfiguration N) : observe i j σ (C c) = c := by
  simp [observe]

theorem observe_move (a : Site) (W : Word) (σ : SpinConfiguration N) :
    observe i j σ (move a W) = observe i j (fun x => σ (x + a)) W := by
  rw [observe, move, aeval_rename]
  rfl

theorem continuous_observe (W : Word) : Continuous fun σ => observe i j σ W := by
  induction W using MvPolynomial.induction_on with
  | C c => simpa only [observe_C] using continuous_const
  | add p q hp hq =>
    simp only [map_add]
    exact Continuous.add hp hq
  | mul_X p l hp =>
    simp only [map_mul]
    refine hp.mul ?_
    have hc : Continuous fun σ : SpinConfiguration N => coord i j (σ l.1) :=
      (continuous_coord i j).comp (continuous_apply l.1)
    rcases l with ⟨x, _ | _⟩
    · simpa [observe, letter] using hc
    · have h := Complex.continuous_conj.comp hc
      simp only [Function.comp_def] at h
      simpa [observe, letter] using h

/-- The word of `Y_d`, with an arbitrary constant in place of the two-point function. -/
def centred (p d : Window) (v : ℝ) : Word := C (1 / 2) * leg p ^ 2 * anti d - C v * leg p

theorem observe_centred (ν : ProbabilityMeasure (SpinConfiguration N)) (p d : Window)
    (σ : SpinConfiguration N) :
    observe i j σ (centred p d (two i j ν p d)) = word i j ν p d σ := by
  simp only [centred, map_sub, map_mul, map_pow, observe_C, observe_leg, observe_anti, word]
  push_cast
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace
end
