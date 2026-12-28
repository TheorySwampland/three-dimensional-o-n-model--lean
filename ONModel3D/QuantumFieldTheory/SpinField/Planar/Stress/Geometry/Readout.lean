module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Agreement of the vector two-probe insertion with the separated scalar
integral. Coincidences are removed by a volume statement, independently
of the representative chosen for the mixed kernel there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology

namespace Geometry.Probe

open Filter MeasureTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
  (IsCompactFamily IsTensorTest IsSeparated StressInsertion)
open StressTensor.Charge (e jac insertion shell probes Window)
open Geometry.Color (pair kernel)

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ B : ℝ} {μ : FieldLaw 2} {T : Insertion}

/-- Evaluating the finite color sum selects precisely the chosen ordered pair. -/
theorem spin_density (i j : Fin 2) (a b : RealTest)
    (F : Point 2 → (Fin 2 → Fin 2) → Config 2 2 → ℝ) (p : Point 2 × Config 2 2) :
    spinTestDensity ![spin i a, spin j b] F p =
      F p.1 ![i, j] p.2 * ∏ d, ![a, b] d (p.2 d) := by
  unfold spinTestDensity
  rw [Finset.sum_eq_single ![i, j]]
  · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, spin_component,
      ite_true]
  · intro l _ h
    have hn : l 0 ≠ i ∨ l 1 ≠ j := by
      by_contra! he
      apply h
      funext d
      fin_cases d
      · exact he.1
      · exact he.2
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, spin_component]
    rcases hn with h₀ | h₁
    · rw [ite_eq_right h₀, zero_mul, mul_zero]
    · rw [ite_eq_right h₁, mul_zero, mul_zero]
  · simp

theorem cons_eq_append (x : Point 2) (y : Config 2 2) : Fin.cons x y = Fin.append ![x] y := by
  funext i
  fin_cases i <;> rfl

theorem pair_readout (hg : IsPolarized G) (i j : Fin 2)
    (a b : RealTest) (H : Point 2 → Tensor) {p : Point 2 × Config 2 2}
    (hi : Function.Injective (Fin.cons p.1 p.2)) :
    (spinTestDensity ![spin i a, spin j b] (fun x l y =>
      G 3 (Fin.cons (.inr (H x)) (.inl ∘ l)) (Fin.cons x y)) p) =
        (kernel hg (pair i j) 1 2 ![p.1] p.2 ![H p.1]) * ∏ d, ![a, b] d (p.2 d) := by
  rw [spin_density, cons_eq_append]
  rw [cons_eq_append] at hi
  rw [Color.kernel_apply hg (pair i j) (x := ![p.1]) (y := p.2) hi]
  have he : Fin.cons (α := fun _ => Fin 2 ⊕ Tensor) (.inr (H p.1)) (.inl ∘ ![i, j]) =
      Color.labels (pair i j) 2 ![H p.1] := by
    funext d
    fin_cases d <;> rfl
  rw [he]

theorem separated_pair (hi : IsStressInsertion G Δ B T) (hg : IsPolarized G)
    (i j : Fin 2) {a b : RealTest} (hab : IsCompactFamily ![a, b])
    {H : Point 2 → Tensor} (hH : IsTensorTest H)
    (hsep : ∀ x ∈ tsupport H, ∀ y : Config 2 2,
        (∀ d, y d ∈ tsupport ⇑(![a, b] d)) → IsSeparated ![x] y) :
    let density := fun p : Point 2 × Config 2 2 =>
      (kernel hg (pair i j) 1 2 ![p.1] p.2 ![H p.1]) * ∏ d, ![a, b] d (p.2 d)
    Integrable density ∧ T 2 ![spin i a, spin j b] H = ∫ p, density p := by
  have hxy (x) (hx : x ∈ tsupport H) (y : Config 2 2)
      (hy : ∀ d, y d ∈ tsupport ⇑(![spin i a, spin j b] d)) :
      Function.Injective (Fin.cons x y) := by
    rw [cons_eq_append]
    apply hsep x hx y
    intro d
    fin_cases d
    · exact component_support i a (hy 0)
    · exact component_support j b (hy 1)
  obtain ⟨hu, ht⟩ := hi.separated _ _ (compact_pair i j hab) H hH hxy
  have he := (ae_injective_cons 2).mono fun p hp => pair_readout hg i j a b H hp
  exact ⟨hu.congr he, ht.trans (integral_congr_ae he)⟩

/-- Restrict the joint insertion to a fixed list of spin labels. -/
def readout (hg : IsPolarized G) (T : Insertion) (l : ℕ → Fin 2) : StressInsertion where
  kernel := kernel hg l
  smeared m H f := T m (fun d => spin (l d.val) (f d)) H

/-- At positive scale the matrix remainder of the local dilation is a
separated stress window. This uses no microscopic stress realization. -/
theorem insertion_eq (hp : G.IsPrimary (fun _ => Δ)) (hg : IsPolarized G) (hi : IsStressInsertion G Δ B T)
    (i j : Fin 2) {t : ℝ} {χ : ℝ → ℝ} {f F : Point 2 → ℝ}
    (w : Window Δ χ f F) (ht : 0 < t) (hd : StressTensor.Charge.Separated χ f F t)
    (hint : Integrable (insertion Δ (polarizedAmplitude Δ hg i j) χ f t) volume)
    {a b : RealTest} (ha : ∀ x, a (t ^ 2 • x) = f x) (hb : ∀ y, b (e + t ^ 2 • y) = f y)
    {H : Point 2 → Tensor} (hs : IsTensorTest H) (hH : ∀ u, H (t • u) = shell χ u) :
    (∫ p, insertion Δ (polarizedAmplitude Δ hg i j) χ f t p) =
      jac t * T 2 ![spin i a, spin j b] H := by
  have hab := StressTensor.Charge.compact_pair
    (StressTensor.Charge.dilated_support (sq_pos_of_pos ht) ha w.compact).1
    (StressTensor.Charge.outer_support (sq_pos_of_pos ht) hb w.compact).1
  obtain ⟨hu, he⟩ := separated_pair hi hg i j hab hs (w.test_separation ht hd ha hb hH)
  have h3 := StressTensor.ThreePoint.three_point (Color.kernel_primary hg hp (pair i j))
    (Color.kernel_traceless hg (pair i j))
  rw [he]
  exact StressTensor.Charge.triple_integral hu ht hint
    (StressTensor.Charge.insertion_point (T := readout hg T (pair i j)) ht hd h3 ha hb hH)

end Geometry.Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
