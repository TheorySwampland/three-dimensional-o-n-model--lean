module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Base
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Head

/-! Sums of masses over all choices of several labels in one finite set of sites,
replica/reserve.md. The labels are independent, so a sum over all choices is the mass with
one window in place of each label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward

open MeasureTheory Finset
open Duration (Window window spread windowed unit window_unit continuous_window continuous_spread)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Decay.Graph.State (mass)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}
  {S : Finset Site} {n d : ℕ}

/-- The reading of a function against `d` outer labels. -/
def pairing (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (W : Window) (d : ℕ)
    (F : SpinConfiguration N → ℂ) : ℝ :=
  (∫ σ, F σ * conj (window i j W σ) ^ d ∂ν.toMeasure).re / d.factorial

theorem mass_eq (W : Window) (P : Multiset Window) :
    mass i j ν W P = pairing i j ν W P.card fun σ => (P.map fun w => window i j w σ).prod := by
  rw [mass, windowed, pairing]
  simp only [spread, Multiset.map_replicate, Multiset.prod_replicate]

theorem pairing_sum {ι : Type*} (T : Finset ι) {F : ι → SpinConfiguration N → ℂ}
    (hF : ∀ t ∈ T, Continuous (F t)) (W : Window) (d : ℕ) :
    pairing i j ν W d (fun σ => ∑ t ∈ T, F t σ) = ∑ t ∈ T, pairing i j ν W d (F t) := by
  have hc (t : ι) (ht : t ∈ T) : Integrable (fun σ => F t σ * conj (window i j W σ) ^ d) ν.toMeasure :=
    ((hF t ht).mul ((Complex.continuous_conj.comp
      (continuous_window i j W)).pow d)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [pairing, sum_mul]
  rw [integral_finsetSum _ hc, Complex.re_sum, sum_div]

theorem pairing_const_mul (c : ℝ) (F : SpinConfiguration N → ℂ) (W : Window) (d : ℕ) :
    pairing i j ν W d (fun σ => (c : ℂ) * F σ) = c * pairing i j ν W d F := by
  simp only [pairing, mul_assoc]
  rw [integral_const_mul, Complex.re_ofReal_mul, mul_div_assoc]

/-- The sum of the unit windows of a set. -/
def heap (S : Finset Site) : Window := ∑ y ∈ S, unit y

theorem window_heap (S : Finset Site) (σ : SpinConfiguration N) :
    window i j (heap S) σ = ∑ y ∈ S, coord i j (σ y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [heap, window]
  | insert y S hy ih =>
    rw [heap, sum_insert hy, Duration.window_add, window_unit, sum_insert hy]
    exact congrArg _ ih

theorem continuous_site (y : Site) : Continuous fun σ : SpinConfiguration N => coord i j (σ y) :=
  (QuantumFieldTheory.SpinField.Critical.Charge.continuous_coord i j).comp (continuous_apply y)

/-- The labels of a choice of sites. -/
def chosen (Y : Fin n → Site) : Multiset Window := univ.val.map fun a => unit (Y a)

theorem chosen_card (Y : Fin n → Site) : (chosen Y).card = n := by simp [chosen]

theorem chosen_nonneg (Y : Fin n → Site) : ∀ g ∈ chosen Y, 0 ≤ g := fun g hg => by
  obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hg
  exact Duration.unit_nonneg _

theorem chosen_prod (Y : Fin n → Site) (σ : SpinConfiguration N) :
    ((chosen Y).map fun w => window i j w σ).prod = ∏ a, coord i j (σ (Y a)) := by
  rw [chosen, Multiset.map_map]
  simp only [Function.comp_def, window_unit]
  rfl

/-- The sum over all choices, in the presence of a table `P`. -/
theorem sum_chosen (P : Multiset Window) (S : Finset Site) (n : ℕ) :
    ∑ Y ∈ Fintype.piFinset fun _ : Fin n => S, mass i j ν W (P + chosen Y) =
      mass i j ν W (P + Multiset.replicate n (heap S)) := by
  let F (σ : SpinConfiguration N) : ℂ := (P.map fun w => window i j w σ).prod
  have hF : Continuous F := Product.continuous_multiset P fun w => continuous_window i j w
  have h1 (Y : Fin n → Site) : mass i j ν W (P + chosen Y) =
      pairing i j ν W (P.card + n) fun σ => F σ * ∏ a, coord i j (σ (Y a)) := by
    rw [mass_eq, Multiset.card_add, chosen_card]
    simp only [Multiset.map_add, Multiset.prod_add, chosen_prod, F]
  have h2 : mass i j ν W (P + Multiset.replicate n (heap S)) =
      pairing i j ν W (P.card + n) fun σ => ∑ Y ∈ Fintype.piFinset fun _ : Fin n => S,
        F σ * ∏ a, coord i j (σ (Y a)) := by
    rw [mass_eq, Multiset.card_add, Multiset.card_replicate]
    refine congrArg _ (funext fun σ => ?_)
    rw [← mul_sum, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      Multiset.prod_replicate, window_heap, ← prod_univ_sum (fun _ : Fin n => S)
        fun _ y => coord i j (σ y), prod_const, card_univ, Fintype.card_fin]
  simp only [h1]
  rw [h2]
  exact (pairing_sum _ (F := fun (Y : Fin n → Site) σ => F σ * ∏ a, coord i j (σ (Y a)))
    (fun Y _ => hF.mul (continuous_finsetProd _ fun a _ => continuous_site (Y a))) W _).symm

/-- The sum over all choices, with two different places doubled and weighted. -/
theorem sum_doubled (c : Site → ℝ) (S : Finset Site) {a b : Fin (n + 2)} (hab : a ≠ b) :
    ∑ Y ∈ Fintype.piFinset fun _ : Fin (n + 2) => S,
        c (Y a) * c (Y b) * mass i j ν W (unit (Y a) ::ₘ unit (Y b) ::ₘ chosen Y) =
      ∑ y ∈ S, ∑ y' ∈ S, c y * c y' * mass i j ν W
        (({unit y, unit y, unit y', unit y'} : Multiset Window) +
          Multiset.replicate n (heap S)) := by
  let G (e : Fin (n + 2)) (y : Site) (σ : SpinConfiguration N) : ℂ :=
    if e = a ∨ e = b then (c y : ℂ) * coord i j (σ y) ^ 2 else coord i j (σ y)
  have hG (e) (y) : Continuous (G e y) := by
    simp only [G]
    split_ifs
    exacts [continuous_const.mul ((continuous_site y).pow 2), continuous_site y]
  have hprod (H : Fin (n + 2) → ℂ) : ∏ e, H e = H a * (H b * ∏ e ∈ (univ.erase a).erase b, H e) := by
    rw [mul_prod_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), mul_prod_erase _ _ (mem_univ a)]
  have hcard : ((univ.erase a).erase b : Finset (Fin (n + 2))).card = n := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, mem_univ b⟩), card_erase_of_mem (mem_univ a),
      card_univ, Fintype.card_fin]
    omega
  have hout (e) (he : e ∈ (univ.erase a).erase b) : ¬(e = a ∨ e = b) := by
    simp only [mem_erase, mem_univ, and_true] at he
    tauto
  have h1 (Y : Fin (n + 2) → Site) :
      c (Y a) * c (Y b) * mass i j ν W (unit (Y a) ::ₘ unit (Y b) ::ₘ chosen Y) =
        pairing i j ν W (n + 4) fun σ => ∏ e, G e (Y e) σ := by
    rw [mass_eq, ← pairing_const_mul, Multiset.card_cons, Multiset.card_cons, chosen_card]
    refine congrArg _ (funext fun σ => ?_)
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_cons, chosen_prod,
      hprod, hprod fun e => G e (Y e) σ, prod_congr rfl fun e he =>
        show G e (Y e) σ = coord i j (σ (Y e)) from ite_eq_right (hout e he)]
    simp only [G, true_or, or_true, ite_true, window_unit]
    push_cast
    ring
  have h2 (y y' : Site) : c y * c y' * mass i j ν W
      (({unit y, unit y, unit y', unit y'} : Multiset Window) + Multiset.replicate n (heap S)) =
        pairing i j ν W (n + 4) fun σ => ((c y : ℂ) * coord i j (σ y) ^ 2) *
          (((c y' : ℂ) * coord i j (σ y') ^ 2) * (∑ x ∈ S, coord i j (σ x)) ^ n) := by
    rw [mass_eq, ← pairing_const_mul]
    have hc : (({unit y, unit y, unit y', unit y'} : Multiset Window) +
        Multiset.replicate n (heap S)).card = n + 4 := by simp
    rw [hc]
    refine congrArg _ (funext fun σ => ?_)
    simp only [Multiset.map_add, Multiset.prod_add, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_replicate,
      Multiset.prod_replicate, window_unit, window_heap]
    push_cast
    ring
  have hZ : Continuous fun σ : SpinConfiguration N => (∑ x ∈ S, coord i j (σ x)) ^ n :=
    (continuous_finsetSum _ fun x _ => continuous_site x).pow n
  have hD (y : Site) : Continuous fun σ : SpinConfiguration N => (c y : ℂ) * coord i j (σ y) ^ 2 :=
    continuous_const.mul ((continuous_site y).pow 2)
  simp only [h1, h2]
  rw [← pairing_sum _ fun Y _ => continuous_finsetProd _ fun e _ => hG e (Y e)]
  have h3 (y : Site) : ∑ y' ∈ S, pairing i j ν W (n + 4) (fun σ => ((c y : ℂ) * coord i j (σ y) ^ 2) *
      (((c y' : ℂ) * coord i j (σ y') ^ 2) * (∑ x ∈ S, coord i j (σ x)) ^ n)) = _ :=
    (pairing_sum S (fun y' _ => (hD y).mul ((hD y').mul hZ)) W (n + 4)).symm
  simp only [h3]
  rw [← pairing_sum _ fun y _ => continuous_finsetSum _ fun y' _ => (hD y).mul ((hD y').mul hZ)]
  refine congrArg _ (funext fun σ => ?_)
  rw [← prod_univ_sum (fun _ : Fin (n + 2) => S) fun e y => G e y σ, hprod,
    prod_congr rfl fun e he => sum_congr rfl fun y _ =>
      show G e y σ = coord i j (σ y) from ite_eq_right (hout e he), prod_const, hcard]
  simp only [G, true_or, or_true, ite_true, sum_mul, mul_sum]
  exact sum_comm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward
end
