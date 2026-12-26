module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour.Expansion

/-! The open chain is the nonnegative integral in the cell model. At each
end only the values of the potential on the windows matter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour

open Finset MeasureTheory Filter
open Fat
open Mass (Space)
open Chain (newton)
open scoped ComplexConjugate
open scoped Classical ENNReal Topology


variable {D g : ℕ} {f f' F F' : Space → ℝ} {x : Cell}

/-- Agreement of a trial potential with an ordinary window at one mark. -/
def Fits (g : ℕ) (x : Cell) (f F : Space → ℝ) : Prop :=
  ∀ p ∈ room g x, newton f p = F p

theorem step_nonneg (hF : ∀ p, 0 ≤ F p) (hx : Fits g x f F) (p : Space) :
    0 ≤ step g x f p := by
  rw [step]
  by_cases h : bump g x p = 0
  · rw [h, zero_mul]
  · rw [hx p (bump_room h)]
    exact mul_nonneg (bump_nonneg _ _ _) (hF p)

theorem newton_nonneg (hf : ∀ p, 0 ≤ f p) (p : Space) : 0 ≤ newton f p :=
  integral_nonneg fun q => mul_nonneg (hf q) (by positivity)

/-- One relay becomes the Newton potential at the new end of the chain. -/
theorem relay_step (hf : Window D f) (hx : x ∈ cube D g) (hF : ∀ p, 0 ≤ F p)
    (he : Fits g x f F) :
    relay g (fun p => ENNReal.ofReal (F p)) [x] =
      fun p => ENNReal.ofReal (newton (step g x f) p) := by
  have hw := step_window hx hf
  funext p
  rw [relay, newton, ofReal_integral_eq_lintegral_ofReal
    (Hit.integrable_newton hw.cont hw.compact _) (.of_forall fun q =>
      mul_nonneg (step_nonneg hF he q) (by positivity))]
  refine lintegral_congr fun q => ?_
  rw [relay, step]
  by_cases h : bump g x q = 0
  · simp [h]
  rw [he q (bump_room h), mul_assoc, ENNReal.ofReal_mul (bump_nonneg _ _ _),
    ENNReal.ofReal_mul (hF _), mul_comm (ENNReal.ofReal (F q))]

theorem passage_walk {l : List Cell} (hl : l ≠ []) (hD : ∀ x ∈ l, x ∈ cube D g)
    (hf : Window D f) (hf' : Window D f') (hF : Continuous F) (hF' : Continuous F')
    (hn : ∀ p, 0 ≤ F p) (hn' : ∀ p, 0 ≤ F' p) (he : ∀ x ∈ l, Fits g x f F)
    (he' : ∀ x ∈ l, Fits g x f' F') :
    passage g (fun p => ENNReal.ofReal (F p)) (fun p => ENNReal.ofReal (F' p)) l ≠ ∞ ∧
      (passage g (fun p => ENNReal.ofReal (F p)) (fun p => ENNReal.ofReal (F' p)) l).toReal =
        Hit.pair f' (walk g f l) := by
  induction l generalizing f F with
  | nil => exact absurd rfl hl
  | cons x l ih =>
    have hx := hD _ List.mem_cons_self
    have he₀ := he _ List.mem_cons_self
    have hw := step_window hx hf
    have hn₀ := step_nonneg hn he₀
    rw [walk]
    cases l with
    | nil =>
      have he₁ := he' _ List.mem_cons_self
      have hint := Hit.integrable_pair hw.cont hw.compact hf'.cont hf'.compact
      have hpos : ∀ p, 0 ≤ step g x f p * newton f' p := by
        intro p
        by_cases h : bump g x p = 0
        · simp [step, h]
        · rw [he₁ p (bump_room h)]
          exact mul_nonneg (hn₀ p) (hn' p)
      have h1 : passage g (fun p => ENNReal.ofReal (F p)) (fun p => ENNReal.ofReal (F' p)) [x] =
          ENNReal.ofReal (Hit.pair (step g x f) f') := by
        rw [Hit.pair, ofReal_integral_eq_lintegral_ofReal hint (.of_forall hpos), passage, relay]
        refine lintegral_congr fun p => ?_
        by_cases h : bump g x p = 0
        · simp [h, step]
        rw [step, he₀ p (bump_room h), he₁ p (bump_room h), mul_assoc,
          ENNReal.ofReal_mul (bump_nonneg _ _ _), ENNReal.ofReal_mul (hn _)]
      rw [h1, walk, Hit.pair_comm hf'.cont hf'.compact hw.cont hw.compact]
      exact ⟨ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (integral_nonneg hpos)⟩
    | cons y l =>
      have h1 := passage_split (g := g) hF.measurable.ennreal_ofReal hF'.measurable.ennreal_ofReal [x] l y
      rw [List.reverse_singleton, List.singleton_append, relay_step hf hx hn he₀] at h1
      rw [h1]
      exact ih (List.cons_ne_nil _ _) (fun z hz => hD z (List.mem_cons_of_mem _ hz)) hw
        (Hit.continuous_newton hw.cont hw.compact) (newton_nonneg hn₀) (fun _ _ _ _ => rfl)
        (fun z hz => he' z (List.mem_cons_of_mem _ hz))

theorem passage_scale {t : ℝ} (ht : 0 ≤ t) (g : ℕ) (F F' : Space → ℝ) (l : List Cell) :
    passage g (fun p => ENNReal.ofReal (t * F p)) (fun p => ENNReal.ofReal (F' p)) l =
      ENNReal.ofReal t * passage g (fun p => ENNReal.ofReal (F p))
        (fun p => ENNReal.ofReal (F' p)) l := by
  cases l with
  | nil => rw [passage, passage, mul_zero]
  | cons x l =>
    rw [passage, passage, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_mul ht]
    ring

theorem scaled_walk {l : List Cell} (hl : l ≠ []) (hD : ∀ x ∈ l, x ∈ cube D g)
    (hf : Window D f) (hf' : Window D f') (hF : Continuous F) (hF' : Continuous F')
    (hn : ∀ p, 0 ≤ F p) (hn' : ∀ p, 0 ≤ F' p) (he : ∀ x ∈ l, Fits g x f F)
    (he' : ∀ x ∈ l, Fits g x f' F') {t : ℝ} (ht : 0 ≤ t) :
    passage g (fun p => ENNReal.ofReal (t * F p)) (fun p => ENNReal.ofReal (F' p)) l ≠ ∞ ∧
      (passage g (fun p => ENNReal.ofReal (t * F p)) (fun p => ENNReal.ofReal (F' p)) l).toReal =
        t * Hit.pair f' (walk g f l) := by
  obtain ⟨h, h1⟩ := passage_walk hl hD hf hf' hF hF' hn hn' he he'
  rw [passage_scale ht, ENNReal.toReal_mul, h1, ENNReal.toReal_ofReal ht]
  exact ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top h, rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Colour
end
