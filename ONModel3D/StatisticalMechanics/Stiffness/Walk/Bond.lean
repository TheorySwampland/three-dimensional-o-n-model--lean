module

public import ONModel3D.StatisticalMechanics.Stiffness.Walk.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Color.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The energy over the bonds in terms of the rates of the jumps, and the energy of the
powers of the expected losses in a box over all bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk

open MeasureTheory Function Set Filter ProbabilityTheory
open Color hiding climb rise excess
open Mark (Axes)
open Directional (adjacent)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical Topology ENNReal

variable {N : ℕ+} {β p R : ℝ} {E : Axes N} {x y : Site} {η : SpinConfiguration N}
  {Q S : Finset Site} {g : Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem conductance_eq (β : ℝ) (E : Axes N) (η : SpinConfiguration N) (e : LatticeBond) :
    Retain.conductance β E η e = rate β E e.1 (target e) η + rate β E (target e) e.1 η := by
  have h1 : target e ∈ adjacent e.1 := Directional.mem_adjacent.mpr ⟨e.2, .inl rfl⟩
  rw [Retain.conductance, rate, rate, ite_eq_left h1, ite_eq_left (Directional.adjacent_symm h1)]
  ring

theorem sum_forward_le {f : Site → Site → ℝ} (hf : ∀ x y, 0 ≤ f x y) (F : Finset LatticeBond)
    (hF : ∀ e ∈ F, e.1 ∈ S) : ∑ e ∈ F, f e.1 (target e) ≤
      ∑ x ∈ S, ∑ i : Fin 3, f x (x + Pi.single i 1) := by
  have h1 := Finset.sum_product S (Finset.univ : Finset (Fin 3))
    (fun e : LatticeBond => f e.1 (target e))
  refine le_trans ?_ h1.le
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_product.mpr
    ⟨hF e he, Finset.mem_univ _⟩) fun _ _ _ => hf _ _

theorem sum_backward_le {f : Site → Site → ℝ} (hf : ∀ x y, 0 ≤ f x y) (F : Finset LatticeBond)
    (hF : ∀ e ∈ F, target e ∈ S) : ∑ e ∈ F, f (target e) e.1 ≤
      ∑ x ∈ S, ∑ i : Fin 3, f x (x - Pi.single i 1) := by
  let q (e : LatticeBond) : LatticeBond := (target e, e.2)
  let k (e : LatticeBond) : ℝ := f e.1 (e.1 - Pi.single e.2 1)
  have h1 : ∑ e ∈ S ×ˢ (Finset.univ : Finset (Fin 3)), k e =
      ∑ x ∈ S, ∑ i : Fin 3, f x (x - Pi.single i 1) := Finset.sum_product S _ k
  have h2 (e : LatticeBond) : k (q e) = f (target e) e.1 :=
    congrArg (f (target e)) (add_sub_cancel_right e.1 (Pi.single e.2 1))
  have hinj : Function.Injective q := fun e e' h => by
    have h3 : (q e).1 = (q e').1 := congrArg Prod.fst h
    have h4' : (q e).2 = (q e').2 := congrArg Prod.snd h
    have h4 : e.2 = e'.2 := h4'
    refine Prod.ext ?_ h4
    have h5 : e.1 + Pi.single e.2 1 = e'.1 + Pi.single e'.2 1 := h3
    rw [h4] at h5
    exact add_right_cancel h5
  rw [← h1, ← Finset.sum_congr rfl fun e _ => h2 e, ← Finset.sum_image (f := k) hinj.injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_) fun _ _ _ => hf _ _
  obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_product.mpr ⟨hF e' he', Finset.mem_univ _⟩

/-- Each bond is counted by the two jumps across it. -/
theorem sum_conductance_le (hβ : 0 ≤ β) (E : Axes N) (η : SpinConfiguration N) (u : Site → ℝ)
    (F : Finset LatticeBond) (hF : ∀ e ∈ F, e.1 ∈ S ∧ target e ∈ S) :
    ∑ e ∈ F, ENNReal.ofReal (Retain.conductance β E η e * (u (target e) - u e.1) ^ 2) ≤
      ∑ x ∈ S, ∑ y ∈ adjacent x, ENNReal.ofReal (rate β E x y η * (u x - u y) ^ 2) := by
  let f (x y : Site) : ℝ := rate β E x y η * (u x - u y) ^ 2
  have hf (x y : Site) : 0 ≤ f x y := mul_nonneg (rate_nonneg hβ E x y η) (sq_nonneg _)
  have h1 (e : LatticeBond) : Retain.conductance β E η e * (u (target e) - u e.1) ^ 2 =
      f e.1 (target e) + f (target e) e.1 := by
    rw [conductance_eq]
    ring
  have h2 : ∑ x ∈ S, ∑ y ∈ adjacent x, ENNReal.ofReal (f x y) =
      ENNReal.ofReal (∑ x ∈ S, ∑ y ∈ adjacent x, f x y) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun x _ => Finset.sum_nonneg fun y _ => hf x y]
    exact Finset.sum_congr rfl fun x _ => (ENNReal.ofReal_sum_of_nonneg fun y _ => hf x y).symm
  rw [Finset.sum_congr rfl fun e _ => congrArg ENNReal.ofReal (h1 e),
    ← ENNReal.ofReal_sum_of_nonneg fun e _ => add_nonneg (hf _ _) (hf _ _)]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) h2.ge
  rw [Finset.sum_congr rfl fun x _ => sum_adjacent x (f x)]
  simp only [Finset.sum_add_distrib]
  exact add_le_add (sum_forward_le hf F fun e he => (hF e he).1)
    (sum_backward_le hf F fun e he => (hF e he).2)

/-- The endpoints of finitely many bonds. -/
def ends (F : Finset LatticeBond) : Finset Site := F.image Prod.fst ∪ F.image target

theorem mem_ends {F : Finset LatticeBond} {e : LatticeBond} (he : e ∈ F) :
    e.1 ∈ ends F ∧ target e ∈ ends F :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩

theorem measurable_conductance (hβ : 0 ≤ β) (E : Axes N) (e : LatticeBond) :
    Measurable fun η => Retain.conductance β E η e := by
  simp only [conductance_eq]
  exact (measurable_rate hβ E _ _).add (measurable_rate hβ E _ _)

/-- The energy over all bonds of the powers of the expected losses in a box. -/
theorem Walks.lintegral_energy_le (h : Walks β E ν) (hβ : 0 < β) (hp : 2 ≤ p)
    (hi : ∀ᵐ η ∂(shade E ν).toMeasure, η ∈ inner β E) (hR : R ≠ 0) (hg : ∀ x, 0 ≤ g x) (n : ℕ) :
    ∫⁻ η, Retain.energy β E η (fun x => boxedLoss hβ.le E (push β R E Q g) n x η ^ (p / 2))
      ∂(shade E ν).toMeasure ≤ fuel β R E ν Q g p := by
  let W := boxedLoss hβ.le E (push β R E Q g) n
  have hWm (y : Site) : Measurable (W y) :=
    measurable_boxedLoss hβ.le E (measurable_push hβ.le R E Q g) n y
  have hm (e : LatticeBond) : Measurable fun η => ENNReal.ofReal (Retain.conductance β E η e *
      (W (target e) η ^ (p / 2) - W e.1 η ^ (p / 2)) ^ 2) :=
    ((measurable_conductance hβ.le E e).mul ((((hWm _).pow_const _).sub
      ((hWm _).pow_const _)).pow_const 2)).ennreal_ofReal
  have hterm (x y : Site) : Measurable fun η => ENNReal.ofReal
      (rate β E x y η * (W x η ^ (p / 2) - W y η ^ (p / 2)) ^ 2) :=
    ((measurable_rate hβ.le E x y).mul ((((hWm x).pow_const _).sub
      ((hWm y).pow_const _)).pow_const 2)).ennreal_ofReal
  refine le_trans (le_of_eq (lintegral_tsum fun e => (hm e).aemeasurable)) ?_
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  rw [← lintegral_finsetSum _ fun e _ => hm e]
  refine (lintegral_mono fun η => sum_conductance_le hβ.le E η (fun x => W x η ^ (p / 2)) F
    (S := ends F ∪ box n) fun e he => ⟨Finset.mem_union_left _ (mem_ends he).1,
      Finset.mem_union_left _ (mem_ends he).2⟩).trans ?_
  refine le_trans (le_of_eq (lintegral_finsetSum _ fun x _ =>
    Finset.measurable_fun_sum _ fun y _ => hterm x y)) ?_
  exact h.boxed_energy_le hβ hp hi hR hg Finset.subset_union_right

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Walk
end
