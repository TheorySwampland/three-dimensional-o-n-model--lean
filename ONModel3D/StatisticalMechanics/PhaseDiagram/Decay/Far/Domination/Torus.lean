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

/-- The spins of a finite set. -/
def lookOn (B : Finset Site) (σ : SpinConfiguration N) : {x // x ∈ B} → Spin N := fun x => σ x.1

theorem continuous_lookOn (B : Finset Site) : Continuous (lookOn (N := N) B) :=
  continuous_pi fun x => continuous_apply x.1

/-- The configuration of the lattice with given spins in a finite set. -/
def fillOn (B : Finset Site) (ζ : {x // x ∈ B} → Spin N) (x : Site) : Spin N :=
  if h : x ∈ B then ζ ⟨x, h⟩ else ⟨EuclideanSpace.single ⟨0, N.pos⟩ 1, by simp⟩

theorem continuous_fillOn (B : Finset Site) : Continuous (fillOn (N := N) B) :=
  continuous_pi fun x => by
    unfold fillOn
    split_ifs
    exacts [continuous_apply _, continuous_const]

theorem dist_fillOn_le {B : Finset Site} (ζ ζ' : {x // x ∈ B} → Spin N) (x : Site) :
    ‖(fillOn B ζ x).val - (fillOn B ζ' x).val‖ ≤ dist ζ ζ' := by
  rw [← dist_eq_norm, ← Subtype.dist_eq, fillOn, fillOn]
  split_ifs
  exacts [dist_le_pi_dist ζ ζ' _, (dist_self _).trans_le dist_nonneg]

theorem fillOn_look {B : Finset Site} (σ : SpinConfiguration N) {x : Site} (hx : x ∈ B) :
    fillOn B (lookOn B σ) x = σ x := dite_eq_left hx

/-- The site of a finite set over a site of the torus. -/
def backOn (p : Site →+ T) (B : Finset Site) : T → Site := invFunOn p (B : Set Site)

omit [Fintype T] [DecidableEq T] in
theorem backOn_apply {B : Finset Site} (hp : Set.InjOn p (B : Set Site)) {x : Site} (hx : x ∈ B) :
    backOn p B (p x) = x := hp.leftInvOn_invFunOn (Finset.mem_coe.mpr hx)

/-- The spins of the torus with given spins in the image of a finite set. -/
def liftOn (p : Site →+ T) (B : Finset Site) (ζ : {x // x ∈ B} → Spin N) (t : T) : Spin N :=
  fillOn B ζ (backOn p B t)

omit [Fintype T] [DecidableEq T] in
theorem continuous_liftOn (p : Site →+ T) (B : Finset Site) : Continuous (liftOn (N := N) p B) :=
  continuous_pi fun t => (continuous_apply (backOn p B t)).comp (continuous_fillOn B)

omit [Fintype T] in
theorem liftOn_look {B : Finset Site} (hp : Set.InjOn p (B : Set Site)) (η : T → Spin N) {t : T}
    (ht : t ∈ B.image p) : liftOn p B (lookOn B (extendPeriod p η)) t = η t := by
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
  rw [liftOn, backOn_apply hp hx, fillOn_look _ hx]
  rfl

/-- The configuration of the lattice with given spins in the box. -/
abbrev fill (r : ℕ) : ({x // x ∈ box r} → Spin N) → Site → Spin N := fillOn (box r)

theorem continuous_fill (r : ℕ) : Continuous (fill (N := N) r) := continuous_fillOn (box r)

theorem dist_fill_le (ζ ζ' : {x // x ∈ box r} → Spin N) (x : Site) :
    ‖(fill r ζ x).val - (fill r ζ' x).val‖ ≤ dist ζ ζ' := dist_fillOn_le ζ ζ' x

theorem fill_look (σ : SpinConfiguration N) {x : Site} (hx : x ∈ box r) :
    fill r (look r σ) x = σ x := fillOn_look σ hx

/-- The site of the box over a site of the torus. -/
abbrev back (p : Site →+ T) (r : ℕ) : T → Site := backOn p (box r)

omit [Fintype T] [DecidableEq T] in
theorem back_apply (hp : Set.InjOn p (box r : Set Site)) {x : Site} (hx : x ∈ box r) :
    back p r (p x) = x := backOn_apply hp hx

/-- The spins of the torus with given spins in the image of the box. -/
abbrev lift (p : Site →+ T) (r : ℕ) : ({x // x ∈ box r} → Spin N) → T → Spin N := liftOn p (box r)

omit [Fintype T] [DecidableEq T] in
theorem continuous_lift (p : Site →+ T) (r : ℕ) : Continuous (lift (N := N) p r) :=
  continuous_liftOn p (box r)

omit [Fintype T] in
theorem lift_look (hp : Set.InjOn p (box r : Set Site)) (η : T → Spin N) {t : T}
    (ht : t ∈ (box r).image p) : lift p r (look r (extendPeriod p η)) t = η t := liftOn_look hp η ht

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
theorem push_off {B : Finset Site} {w : Window}
    (hp : Set.InjOn p ((B ∪ w.support : Finset Site) : Set Site)) (hw : ∀ x ∈ w.support, x ∉ B) :
    ∀ t ∈ B.image p, push p w t = 0 := by
  intro t ht
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ht
  refine Finset.sum_eq_zero fun x hx => ite_eq_right fun h => hw x hx ?_
  rwa [hp (Finset.mem_coe.mpr (Finset.mem_union_right _ hx))
    (Finset.mem_coe.mpr (Finset.mem_union_left _ hy)) h]

omit [Fintype T] in
theorem push_box {w : Window} (hp : Set.InjOn p ((box r ∪ w.support : Finset Site) : Set Site))
    (hw : ∀ x ∈ w.support, x ∉ box r) : ∀ t ∈ (box r).image p, push p w t = 0 := push_off hp hw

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
