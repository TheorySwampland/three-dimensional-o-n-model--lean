module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Tone
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.RevealGraph
import Mathlib.Tactic.Linarith

/-! A finite graph with a distinguished exterior point, whose edges carry
products of two signs. Reversing the signs on all components disjoint from
the exterior preserves the weight of a relative spin at fixed open edges,
continuity/scalar-variance/finite.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar (Reveal.cluster)

variable {V E : Type*}

/-- The two ends of every edge. The point `none` is the exterior. -/
structure Wiring (V E : Type*) where
  /-- One end. -/
  fst : E → Option V
  /-- The other end. -/
  snd : E → Option V

/-- The sign at a point. The exterior is positive. -/
def signAt (η : V → Bool) (a : Option V) : ℝ := a.elim 1 fun x => sign (η x)

/-- The exponent of a single point. -/
def spot (a : Option V) : V → ℕ := a.elim 0 fun x => Pi.single x 1

theorem abs_signAt (η : V → Bool) (a : Option V) : |signAt η a| = 1 := by
  cases a with
  | none => exact abs_one
  | some x => cases h : η x <;> simp [signAt, sign, h]

theorem monomial_spot [Fintype V] (a : Option V) (η : V → Bool) :
    monomial (spot a) η = signAt η a := by
  cases a with
  | none => exact monomial_zero η
  | some x =>
    simp only [spot, signAt, monomial, Option.elim_some]
    rw [Finset.prod_eq_single x]
    · rw [Pi.single_eq_same, pow_one]
    · intro y _ hy
      rw [Pi.single_eq_of_ne hy, pow_zero]
    · exact fun h => (h (Finset.mem_univ x)).elim

theorem signAt_multiply (σ τ : V → Bool) (a : Option V) :
    signAt (multiplySpins σ τ) a = signAt σ a * signAt τ a := by
  cases a with
  | none => exact (one_mul 1).symm
  | some x =>
    simp only [signAt, Option.elim_some, multiplySpins]
    cases σ x <;> cases τ x <;> norm_num [sign, Bool.xor]

namespace Wiring

/-- The interaction exponents of a wiring. -/
def term (G : Wiring V E) (e : E) : V → ℕ := spot (G.fst e) + spot (G.snd e)

/-- The graph of a set of open edges. -/
def graph (G : Wiring V E) (o : E → Bool) : SimpleGraph (Option V) where
  Adj a b := a ≠ b ∧ ∃ e, o e = true ∧
    ((a = G.fst e ∧ b = G.snd e) ∨ (b = G.fst e ∧ a = G.snd e))
  symm := ⟨fun _ _ ⟨h, e, he, hab⟩ => ⟨h.symm, e, he, hab.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The points joined to the exterior by open edges. -/
def component (G : Wiring V E) (o : E → Bool) : Set (Option V) :=
  Reveal.cluster (G.graph o) {none}

theorem mem_component {G : Wiring V E} {o : E → Bool} {a : Option V} :
    a ∈ G.component o ↔ (G.graph o).Reachable none a :=
  ⟨fun ⟨_, hy, h⟩ => Set.mem_singleton_iff.mp hy ▸ h, fun h => ⟨none, rfl, h⟩⟩

theorem none_mem (G : Wiring V E) (o : E → Bool) : none ∈ G.component o :=
  mem_component.mpr .rfl

theorem ends_reachable (G : Wiring V E) {o : E → Bool} {e : E} (he : o e = true) :
    (G.graph o).Reachable (G.fst e) (G.snd e) := by
  by_cases h : G.fst e = G.snd e
  · rw [h]
  · exact SimpleGraph.Adj.reachable ⟨h, e, he, .inl ⟨rfl, rfl⟩⟩

variable [Fintype V] {G : Wiring V E} {o : E → Bool} {η : V → Bool}

theorem monomial_term (G : Wiring V E) (e : E) (η : V → Bool) :
    monomial (G.term e) η = signAt η (G.fst e) * signAt η (G.snd e) := by
  rw [term, monomial_add, monomial_spot, monomial_spot]

theorem constant_reachable (h : Constant G.term o η) {a b : Option V}
    (hr : (G.graph o).Reachable a b) : signAt η a * signAt η b = 1 := by
  have hs (c : Option V) : signAt η c * signAt η c = 1 := by
    rw [← abs_mul_abs_self, abs_signAt, one_mul]
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hs a
  | @tail u v _ huv ih =>
    obtain ⟨_, e, he, hab⟩ := huv
    have ht := h e he
    rw [monomial_term] at ht
    have hu : signAt η u * signAt η v = 1 := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ht
      · exact (mul_comm ..).trans ht
    calc
      _ = (signAt η a * signAt η u) * (signAt η u * signAt η v) := by
        rw [mul_assoc, ← mul_assoc (signAt η u), hs, one_mul]
      _ = 1 := by rw [ih, hu, one_mul]

theorem constant_component (h : Constant G.term o η) {a : Option V}
    (ha : a ∈ G.component o) : signAt η a = 1 := by
  have := constant_reachable h (mem_component.mp ha)
  rwa [show signAt η none = 1 from rfl, one_mul] at this

private def flip (G : Wiring V E) (o : E → Bool) : V → Bool :=
  fun x => if some x ∈ G.component o then true else false

omit [Fintype V] in
private theorem signAt_flip (G : Wiring V E) (o : E → Bool) (a : Option V) :
    signAt (G.flip o) a = if a ∈ G.component o then 1 else -1 := by
  cases a with
  | none => rw [ite_eq_left (G.none_mem o)]; rfl
  | some x => by_cases h : some x ∈ G.component o <;> simp [signAt, flip, sign, h]

private theorem constant_flip (G : Wiring V E) (o : E → Bool) :
    Constant G.term o (G.flip o) := by
  intro e he
  have hadj := G.ends_reachable he
  have hi : G.fst e ∈ G.component o ↔ G.snd e ∈ G.component o := by
    rw [mem_component, mem_component]
    exact ⟨fun h => h.trans hadj, fun h => h.trans hadj.symm⟩
  rw [monomial_term, signAt_flip, signAt_flip, propext hi]
  split <;> norm_num

variable [DecidableEq V] [Fintype E]

private theorem tone_flip (J : E → ℝ) (o : E → Bool) (p : V → ℕ) (η : V → Bool) :
    tone G.term J o p (multiplySpins (G.flip o) η) = tone G.term J o p η := by
  have h : Constant G.term o (multiplySpins (G.flip o) η) ↔ Constant G.term o η := by
    unfold Constant
    exact forall_congr' fun e => forall_congr' fun he => by
      rw [monomial_multiply, constant_flip G o e he, one_mul]
  rw [tone_eq, tone_eq, propext h]

theorem tone_mean (G : Wiring V E) (J : E → ℝ) (o : E → Bool) (p : V → ℕ) (a : Option V) :
    (∑ η, signAt η a * tone G.term J o p η) =
      if a ∈ G.component o then ∑ η, tone G.term J o p η else 0 := by
  by_cases ha : a ∈ G.component o
  · rw [ite_eq_left ha]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hc : Constant G.term o η
    · rw [constant_component hc ha, one_mul]
    · rw [tone_eq, ite_eq_right hc, mul_zero]
  rw [ite_eq_right ha]
  let f (η : V → Bool) := signAt η a * tone G.term J o p η
  have hs : -(∑ η, f η) = ∑ η, f η := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_bijective (multiplySpins (G.flip o))
      (multiplySpins_involutive _).bijective _ _ fun η => ?_
    unfold f
    rw [tone_flip, signAt_multiply, signAt_flip, ite_eq_right ha, neg_one_mul, neg_mul]
  change (∑ η, f η) = 0
  linarith only [hs]

private theorem half_weight {A : Type*} [Fintype A] (w s : A → ℝ) (f : A → A)
    (hf : Function.Bijective f) (hw : ∀ η, 0 ≤ w η) (he : ∀ η, w (f η) = w η)
    (hs : ∀ η, s (f η) = -s η) :
    (∑ η, w η) ≤ 2 * ∑ η with s η ≤ 0, w η := by
  let g (η : A) := if s η ≤ 0 then w η else 0
  have hg : (∑ η, g η) = ∑ η, g (f η) := (Fintype.sum_bijective f hf (g ∘ f) g
    fun _ => rfl).symm
  rw [Finset.sum_filter, two_mul]
  change _ ≤ (∑ η, g η) + ∑ η, g η
  conv_rhs => rhs; rw [hg]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun η _ => ?_
  unfold g
  rw [hs, he]
  rcases le_total (s η) 0 with h | h
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (ite_nonneg (hw _) le_rfl)
  · rw [ite_eq_left (neg_nonpos.mpr h)]
    exact le_add_of_nonneg_left (ite_nonneg (hw _) le_rfl)

theorem tone_avoid {J : E → ℝ} (hJ : ∀ e, 0 ≤ J e) (o : E → Bool) (p : V → ℕ) (U : Finset V) (w : V → ℝ)
    (hd : ∀ x ∈ U, some x ∉ G.component o) :
    (∑ η, tone G.term J o p η) ≤
      2 * ∑ η with (∑ x ∈ U, w x * signAt η (some x)) ≤ 0, tone G.term J o p η := by
  refine half_weight (tone G.term J o p) (fun η => ∑ x ∈ U, w x * signAt η (some x))
    (multiplySpins (G.flip o)) (multiplySpins_involutive _).bijective (tone_nonneg hJ o p)
    (tone_flip J o p) fun η => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [signAt_multiply, signAt_flip, ite_eq_right (hd x hx), neg_one_mul, mul_neg]

omit [DecidableEq V] in
/-- An edge set with two sources joins them or joins the first one to the exterior. -/
theorem source_reachable {x y : V} {D : E → Bool}
    (h : Allowed G.term (spot (some x) + spot (some y)) D) :
    some x ∈ G.component D ∨ (G.graph D).Reachable (some x) (some y) := by
  by_contra hn
  push Not at hn
  obtain ⟨hx, hy⟩ := hn
  let R := (G.graph D).Reachable (some x)
  let η : V → Bool := fun z => if R (some z) then false else true
  have hv (a : Option V) : signAt η a = if R a then -1 else 1 := by
    cases a with
    | none => rw [ite_eq_right fun hr => hx (mem_component.mpr hr.symm)]; rfl
    | some z => by_cases hr : R (some z) <;> simp [signAt, η, hr, sign]
  have hp : character G.term D η = 1 := by
    refine Finset.prod_eq_one fun e _ => ?_
    split
    · rename_i he
      have hadj := G.ends_reachable he
      have hiff : R (G.fst e) ↔ R (G.snd e) :=
        ⟨fun h => h.trans hadj, fun h => h.trans hadj.symm⟩
      rw [monomial_term, hv, hv, propext hiff]
      split <;> norm_num
    · rfl
  have hh := h η
  rw [hp, monomial_add, monomial_spot, monomial_spot, hv, hv,
    ite_eq_left (show R (some x) from .rfl), ite_eq_right hy] at hh
  norm_num at hh

end Wiring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
