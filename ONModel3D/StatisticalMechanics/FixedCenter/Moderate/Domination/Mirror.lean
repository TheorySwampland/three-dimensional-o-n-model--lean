module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Logic.Function.DependsOn

/-! Reflection of a finite graph whose edges carry a label at each end, section 2 of
research/critical-state/work/moderate.md. The kernel of an edge is the pairing of two
features. For every value of the features on the edges across the mirror, the weight is
the product of two functions, one for each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open MeasureTheory

variable {V E : Type}

/-- A reflection of a graph with the ends `(e, false)` and `(e, true)` of every edge `e`.
An edge between the two sides is mapped to itself and its ends are exchanged. -/
structure Mirror (site : E × Bool → V) where
  lower : V → Prop
  flip : V ≃ V
  edge : E ≃ E
  turn : E → Bool
  flip_flip : ∀ v, flip (flip v) = v
  edge_edge : ∀ e, edge (edge e) = e
  turn_edge : ∀ e, turn (edge e) = turn e
  site_edge : ∀ e b, site (edge e, xor b (turn e)) = flip (site (e, b))
  lower_flip : ∀ v, lower (flip v) ↔ ¬ lower v
  cross : ∀ e, ¬ (lower (site (e, false)) ↔ lower (site (e, true))) → edge e = e ∧ turn e = true

variable {B X Ω : Type} [MeasurableSpace Ω] (γ : Measure Ω) (φ : B → X → Ω → ℝ) (w : X → ℝ)

/-- The pairing of two features. -/
def kernel (p q : B) (x y : X) : ℝ := ∫ ω, φ p x ω * φ q y ω ∂γ

theorem kernel_comm (p q : B) (x y : X) : kernel γ φ p q x y = kernel γ φ q p y x := by
  simp only [kernel, mul_comm]

variable (site : E × Bool → V)

/-- The factor of one edge in a table of labels. -/
def bond (t : E × Bool → B) (σ : V → X) (e : E) : ℝ :=
  kernel γ φ (t (e, false)) (t (e, true)) (σ (site (e, false))) (σ (site (e, true)))

namespace Mirror

variable {site} (M : Mirror site)

/-- The reflection of the ends of the edges. -/
def dart (d : E × Bool) : E × Bool := (M.edge d.1, xor d.2 (M.turn d.1))

theorem dart_dart (d : E × Bool) : M.dart (M.dart d) = d := by
  simp [dart, M.edge_edge, M.turn_edge]

theorem site_dart (d : E × Bool) : site (M.dart d) = M.flip (site d) := M.site_edge d.1 d.2

open Classical in
/-- The factor of an edge inside the lower side. -/
def inner (t : E × Bool → B) (σ : V → X) (e : E) : ℝ :=
  if M.lower (site (e, false)) ∧ M.lower (site (e, true)) then bond γ φ site t σ e else 1

open Classical in
/-- The feature at the lower end of an edge across the mirror. -/
def feature (t : E × Bool → B) (σ : V → X) (e : E) (ω : Ω) : ℝ :=
  if M.lower (site (e, false)) then
    if M.lower (site (e, true)) then 1 else φ (t (e, false)) (σ (site (e, false))) ω
  else if M.lower (site (e, true)) then φ (t (e, true)) (σ (site (e, true))) ω else 1

theorem bond_eq [IsProbabilityMeasure γ] (t : E × Bool → B) (σ : V → X) (e : E) :
    bond γ φ site t σ e =
      M.inner γ φ t σ e * M.inner γ φ (t ∘ M.dart) (σ ∘ M.flip) (M.edge e) *
        ∫ ω, M.feature φ t σ e ω * M.feature φ (t ∘ M.dart) (σ ∘ M.flip) e ω ∂γ := by
  have hs (b : Bool) : σ (M.flip (site (M.edge e, b))) = σ (site (e, xor b (M.turn e))) := by
    rw [← M.site_dart, dart, M.edge_edge, M.turn_edge]
  have hl (b : Bool) : M.lower (site (M.edge e, b)) ↔ ¬ M.lower (site (e, xor b (M.turn e))) := by
    rw [← M.lower_flip, ← M.site_dart, dart]
    simp
  have ht (b : Bool) : t (M.dart (M.edge e, b)) = t (e, xor b (M.turn e)) := by
    rw [dart, M.edge_edge, M.turn_edge]
  by_cases h : M.lower (site (e, false)) ↔ M.lower (site (e, true))
  · by_cases h0 : M.lower (site (e, false))
    · have h1 := h.mp h0
      cases hr : M.turn e <;> simp [inner, feature, hl, hr, h0, h1]
    · have h1 : ¬ M.lower (site (e, true)) := fun h' => h0 (h.mpr h')
      cases hr : M.turn e
      · simp [inner, feature, hl, hr, h0, h1, bond, hs, ht]
      · simp [inner, feature, hl, hr, h0, h1, bond, hs, ht, kernel_comm γ φ (t (e, true))]
  · obtain ⟨he, hr⟩ := M.cross e h
    have hs' (b : Bool) : σ (M.flip (site (e, b))) = σ (site (e, !b)) := by
      have := hs b
      rwa [he, hr, Bool.xor_true] at this
    have ht' (b : Bool) : t (M.dart (e, b)) = t (e, !b) := by
      have := ht b
      rwa [he, hr, Bool.xor_true] at this
    by_cases h0 : M.lower (site (e, false))
    · have h1 : ¬ M.lower (site (e, true)) := fun h' => h ⟨fun _ => h', fun _ => h0⟩
      simp [inner, feature, he, h0, h1, bond, kernel, hs', ht']
    · have h1 : M.lower (site (e, true)) := by
        by_contra h'
        exact h ⟨fun a => (h0 a).elim, fun a => (h' a).elim⟩
      simp [inner, feature, he, h0, h1, bond, kernel, hs', ht', mul_comm]

variable [Fintype V] [Fintype E]

open Classical in
/-- The part of the weight which is read on the lower side. -/
def half (t : E × Bool → B) (σ : V → X) (ω : E → Ω) : ℝ :=
  (∏ e, M.inner γ φ t σ e) * (∏ v, if M.lower v then w (σ v) else 1) *
    ∏ e, M.feature φ t σ e (ω e)

open Classical in
theorem half_dependsOn (t : E × Bool → B) (ω : E → Ω) :
    DependsOn (fun σ => M.half γ φ w t σ ω) {v | M.lower v} := by
  intro σ τ h
  replace h : ∀ v, M.lower v → σ v = τ v := h
  have h1 (e : E) : M.inner γ φ t σ e = M.inner γ φ t τ e := by
    unfold inner bond
    split
    · rw [h _ (by tauto), h _ (by tauto)]
    · rfl
  have h2 (e : E) : M.feature φ t σ e = M.feature φ t τ e := by
    funext x
    unfold feature
    split_ifs with h0 h1 h1
    · rfl
    · rw [h _ h0]
    · rw [h _ h1]
    · rfl
  have h3 (v : V) : (if M.lower v then w (σ v) else 1) = if M.lower v then w (τ v) else 1 := by
    split
    · rw [h _ (by assumption)]
    · rfl
  simp only [half, h1, h2]
  congr 2
  exact Finset.prod_congr rfl fun v _ => h3 v

/-- The full weight is the pairing of its two sides. -/
theorem weight_eq [IsProbabilityMeasure γ] (t : E × Bool → B) (σ : V → X) :
    (∏ e, bond γ φ site t σ e) * ∏ v, w (σ v) =
      ∫ ω, M.half γ φ w t σ ω * M.half γ φ w (t ∘ M.dart) (σ ∘ M.flip) ω
        ∂Measure.pi fun _ : E => γ := by
  classical
  have hw : (∏ v, w (σ v)) = (∏ v, if M.lower v then w (σ v) else 1) *
      ∏ v, if M.lower v then w ((σ ∘ M.flip) v) else 1 := by
    rw [← Equiv.prod_comp M.flip fun v => if M.lower v then w ((σ ∘ M.flip) v) else 1,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases h : M.lower v <;> simp [h, M.lower_flip, M.flip_flip]
  simp only [M.bond_eq γ φ t σ, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp M.edge fun e => M.inner γ φ (t ∘ M.dart) (σ ∘ M.flip) e, hw,
    ← integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun e ω => M.feature φ t σ e ω *
      M.feature φ (t ∘ M.dart) (σ ∘ M.flip) e ω), ← integral_const_mul, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [half, Finset.prod_mul_distrib]
  ring

end Mirror

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
