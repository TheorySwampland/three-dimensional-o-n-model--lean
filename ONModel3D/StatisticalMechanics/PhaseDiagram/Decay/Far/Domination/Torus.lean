module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Plane
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination.Modulus
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Predict
import Mathlib.Tactic

/-! The box and the far windows on a torus. The energy of the torus is the energy of a
symmetric coupling, whose sum at every site does not depend on the torus, and the spins of
the box are the spins of its image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination

open MeasureTheory Function Stiffness Stiffness.Predict LayerBridge.Capacity
open LeeYang (mean)
open Markov (spins vectors)
open Duration (Window push)
open scoped InnerProductSpace

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+} {β : ℝ} {p : Site →+ T}
  {r : ℕ}

/-- The coupling of a torus. -/
def link (β : ℝ) (p : Site →+ T) (x z : T) : ℝ := ∑ i : Fin 3,
  ((if z = torusTarget p (x, i) then β else 0) + if x = torusTarget p (z, i) then β else 0)

omit [Fintype T] in
theorem link_symm (x z : T) : link β p x z = link β p z x :=
  Finset.sum_congr rfl fun _ _ => add_comm _ _

omit [Fintype T] in
theorem link_nonneg (hβ : 0 ≤ β) (x z : T) : 0 ≤ link β p x z :=
  Finset.sum_nonneg fun _ _ => add_nonneg (ite_nonneg hβ le_rfl) (ite_nonneg hβ le_rfl)

theorem sum_link (z : T) : ∑ x, link β p x z = 6 * β := by
  simp only [link]
  rw [Finset.sum_comm]
  have h (i : Fin 3) : ∑ x : T, ((if z = torusTarget p (x, i) then β else 0) +
      if x = torusTarget p (z, i) then β else 0) = 2 * β := by
    have h1 (x : T) : z = torusTarget p (x, i) ↔ x = z - p (Pi.single i 1) := by
      rw [torusTarget, eq_sub_iff_add_eq, eq_comm]
    simp only [h1]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  ring

theorem spins_link (η : T → Spin N) : spins (link β p) 0 η = β * torusEnergy p η := by
  have h1 : ∑ x, ∑ z, ∑ i : Fin 3, (if z = torusTarget p (x, i) then β else 0) *
      ⟪(η x).val, (η z).val⟫_ℝ = β * torusEnergy p η := by
    rw [torusEnergy, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  have h2 : ∑ x, ∑ z, ∑ i : Fin 3, (if x = torusTarget p (z, i) then β else 0) *
      ⟪(η x).val, (η z).val⟫_ℝ = β * torusEnergy p η := by
    rw [← h1, Finset.sum_comm]
    simp only [real_inner_comm]
  simp only [spins, action, link, vectors, Finset.sum_mul, add_mul, Finset.sum_add_distrib,
    Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, add_zero]
  rw [h1, h2]
  ring

/-- The mean of a torus state. -/
theorem integral_torus {F : SpinConfiguration N → ℝ} (hF : Continuous F) :
    ∫ σ, F σ ∂(torusState N β p).toMeasure =
      mean (spins (link β p) 0) fun η : T → Spin N => F (extendPeriod p η) := by
  rw [torusState, integral_periodLaw p _ hF, integral_torusLaw]
  simp only [mean, LeeYang.partition, spins_link]
  rfl

/-- The configuration of the lattice with given spins in the box. -/
def fill (r : ℕ) (ζ : {x // x ∈ box r} → Spin N) (x : Site) : Spin N :=
  if h : x ∈ box r then ζ ⟨x, h⟩ else ζ ⟨0, by simp [box]⟩

theorem continuous_fill (r : ℕ) : Continuous (fill (N := N) r) := continuous_pi fun x => by
  unfold fill
  split_ifs
  exacts [continuous_apply _, continuous_apply _]

theorem dist_fill_le (ζ ζ' : {x // x ∈ box r} → Spin N) (x : Site) :
    ‖(fill r ζ x).val - (fill r ζ' x).val‖ ≤ dist ζ ζ' := by
  rw [← dist_eq_norm, ← Subtype.dist_eq, fill, fill]
  split_ifs
  exacts [dist_le_pi_dist ζ ζ' _, dist_le_pi_dist ζ ζ' _]

theorem fill_look (σ : SpinConfiguration N) {x : Site} (hx : x ∈ box r) :
    fill r (look r σ) x = σ x := dite_eq_left hx

/-- The site of the box over a site of the torus. -/
def back (p : Site →+ T) (r : ℕ) : T → Site := invFunOn p (box r : Set Site)

omit [Fintype T] [DecidableEq T] in
theorem back_apply (hp : Set.InjOn p (box r : Set Site)) {x : Site} (hx : x ∈ box r) :
    back p r (p x) = x := hp.leftInvOn_invFunOn (Finset.mem_coe.mpr hx)

/-- The spins of the torus with given spins in the image of the box. -/
def lift (p : Site →+ T) (r : ℕ) (ζ : {x // x ∈ box r} → Spin N) (t : T) : Spin N :=
  fill r ζ (back p r t)

omit [Fintype T] [DecidableEq T] in
theorem continuous_lift (p : Site →+ T) (r : ℕ) : Continuous (lift (N := N) p r) :=
  continuous_pi fun t => (continuous_apply (back p r t)).comp (continuous_fill r)

omit [Fintype T] in
theorem lift_look (hp : Set.InjOn p (box r : Set Site)) (η : T → Spin N) {t : T}
    (ht : t ∈ (box r).image p) : lift p r (look r (extendPeriod p η)) t = η t := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  rw [lift, back_apply hp hx, fill_look _ hx]
  rfl

/-- One component of a window. -/
def signal (w : Window) (e : SpinSpace N) (σ : SpinConfiguration N) : ℝ :=
  w.sum fun x a => a * ⟪e, (σ x).val⟫_ℝ

theorem continuous_signal (w : Window) (e : SpinSpace N) : Continuous (signal w e) :=
  continuous_finsetSum _ fun x _ => continuous_const.mul
    (continuous_const.inner (continuous_subtypeVal.comp (continuous_apply x)))

theorem load_push (w : Window) (e : SpinSpace N) (η : T → Spin N) :
    load (push p w) e η = signal w e (extendPeriod p η) := by
  simp only [load, push, signal, Finsupp.sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single_of_mem (p x) (Finset.mem_univ _) fun t _ ht => by
    rw [ite_eq_right ht.symm, zero_mul]]
  rw [ite_eq_left rfl]
  rfl

omit [Fintype T] in
theorem push_box {w : Window} (hp : Set.InjOn p ((box r ∪ w.support : Finset Site) : Set Site))
    (hw : ∀ x ∈ w.support, x ∉ box r) : ∀ t ∈ (box r).image p, push p w t = 0 := by
  intro t ht
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
  refine Finset.sum_eq_zero fun x hx => ite_eq_right fun h => hw x hx ?_
  rwa [hp (Finset.mem_coe.mpr (Finset.mem_union_right _ hx))
    (Finset.mem_coe.mpr (Finset.mem_union_left _ hy)) h]

/-- The total weight of a window. -/
def mass (w : Window) : ℝ := ∑ x ∈ w.support, |w x|

theorem mass_nonneg (w : Window) : 0 ≤ mass w := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sum_abs_push_le (p : Site →+ T) (w : Window) : ∑ t, |push p w t| ≤ mass w := by
  have h (t : T) : |push p w t| ≤ ∑ x ∈ w.support, if p x = t then |w x| else 0 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun x _ => ?_)
    by_cases hx : p x = t <;> simp [hx]
  refine (Finset.sum_le_sum fun t _ => h t).trans_eq ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by rw [Finset.sum_ite_eq]; simp

omit [Fintype T] in
/-- A quadratic reading of the box is one of its image. -/
theorem diff_push (hp : Set.InjOn p (box r : Set Site)) (c : Site → Site → ℝ) (e f : SpinSpace N)
    (η : T → Spin N) :
    diff ((box r).image p) (fun s t => c (back p r s) (back p r t)) e f (vectors η) =
      diff (box r) c e f (vectors (extendPeriod p η)) := by
  rw [diff, Finset.sum_image hp]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_image hp]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [back_apply hp hx, back_apply hp hz]
  rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Domination
end
