module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! The lower convex envelope after adding a quadratic, as in velocity.md.
Subtracting the quadratic again converts affine minorants into paraboloids.
We record each paraboloid by its height and gradient at the point of evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential

open Set

variable {ι : Type*} [Fintype ι]
local notation "E" => (ι → ℝ)

/-- A paraboloid of curvature `-A`, centered at `x`, below every upper barrier. -/
def Minorant (K : Set E) (U : E → E → ℝ) (A : ℝ) (x : E) (p : ℝ × E) : Prop :=
  ∀ y ∈ K, ∀ v, p.1 + dotProduct p.2 v - A / 2 * dotProduct v v ≤ U y (x + v)

/-- At each point the envelope takes the largest height of a minorant. -/
structure Envelope (K : Set E) (U : E → E → ℝ) (A : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  below : ∀ x, Minorant K U A x (f x, g x)
  maximal : ∀ x p, Minorant K U A x p → p.1 ≤ f x

variable {K : Set (ι → ℝ)} {U : (ι → ℝ) → (ι → ℝ) → ℝ} {A B : ℝ}
  {x : ι → ℝ} {p : ℝ × (ι → ℝ)} {f : (ι → ℝ) → ℝ} {g : (ι → ℝ) → (ι → ℝ)}

theorem Minorant.le (hp : Minorant K U A x p) {y : E} (hy : y ∈ K) : p.1 ≤ U y x := by
  simpa using hp y hy 0

theorem closed_minorant (K : Set E) (U : E → E → ℝ) (A : ℝ) (x : E) :
    IsClosed {p | Minorant K U A x p} := by
  simp only [Minorant, ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ((continuous_fst.add (continuous_snd.dotProduct continuous_const)).sub
      continuous_const) continuous_const

/-- Fixing a lower bound on the height leaves a compact set of candidates.
The inequalities in both coordinate directions bound every component of the gradient. -/
theorem compact_minorant (hne : K.Nonempty) (U : E → E → ℝ) (A : ℝ) (x : E) (z : ℝ) :
    IsCompact {p | z ≤ p.1 ∧ Minorant K U A x p} := by
  classical
  obtain ⟨y, hy⟩ := hne
  let l : E := fun i => z - A / 2 - U y (x + Pi.single i (-1))
  let u : E := fun i => U y (x + Pi.single i 1) - z + A / 2
  have hclosed : IsClosed {p | z ≤ p.1 ∧ Minorant K U A x p} :=
    (isClosed_le continuous_const continuous_fst).inter (closed_minorant K U A x)
  refine (isCompact_Icc (a := (z, l)) (b := (U y x, u))).of_isClosed_subset hclosed ?_
  rintro p ⟨hz, hp⟩
  refine ⟨⟨hz, fun i => ?_⟩, hp.le hy, fun i => ?_⟩
  · have h := hp y hy (Pi.single i (-1))
    simp only [dotProduct_single, Pi.single_eq_same] at h
    change z - A / 2 - U y (x + Pi.single i (-1)) ≤ p.2 i
    linarith
  · have h := hp y hy (Pi.single i 1)
    simp only [dotProduct_single, Pi.single_eq_same] at h
    change p.2 i ≤ U y (x + Pi.single i 1) - z + A / 2
    linarith

theorem exists_envelope (hne : K.Nonempty) (h : ∀ x, ∃ p, Minorant K U A x p) :
    ∃ f g, Envelope K U A f g := by
  have hmax (x : E) : ∃ p, Minorant K U A x p ∧ ∀ q, Minorant K U A x q → q.1 ≤ p.1 := by
    obtain ⟨p, hp⟩ := h x
    obtain ⟨q, ⟨hq, hq'⟩, hm⟩ := (compact_minorant hne U A x p.1).exists_isMaxOn
      ⟨p, le_rfl, hp⟩ continuous_fst.continuousOn
    refine ⟨q, hq', fun r hr => ?_⟩
    rcases le_total p.1 r.1 with h1 | h1
    · exact hm ⟨h1, hr⟩
    · exact h1.trans hq
  choose p hp hm using hmax
  exact ⟨fun x => (p x).1, fun x => (p x).2, hp, hm⟩

theorem Envelope.le (h : Envelope K U A f g) (x : E) {y : E} (hy : y ∈ K) :
    f x ≤ U y x := (h.below x).le hy

/-- Recenter the maximizing paraboloid at a translated point. -/
theorem Envelope.lower (h : Envelope K U A f g) (x v : E) :
    f x + dotProduct (g x) v - A / 2 * dotProduct v v ≤ f (x + v) := by
  refine h.maximal _ (_, g x - A • v) ?_
  intro y hy t
  rw [add_assoc x v t]
  refine le_trans (le_of_eq ?_) (h.below x y hy (v + t))
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm t v]
  ring

/-- A common translation of the upper barriers with uniformly bounded increment
gives the same bound on the envelope. -/
theorem Envelope.shift (h : Envelope K U A f g) {v : E} {b : ℝ}
    (hb : ∀ y ∈ K, ∀ z, U y (z + v) ≤ U y z + b) (x : E) : f (x + v) ≤ f x + b := by
  refine sub_le_iff_le_add.mp (h.maximal x (_, g (x + v)) ?_)
  intro y hy t
  have h1 := h.below (x + v) y hy t
  rw [add_right_comm x v t] at h1
  dsimp only at h1 ⊢
  linarith only [h1, hb y hy (x + t)]

/-- Simultaneous, opposite translations preserve the second difference bound. -/
theorem Envelope.second (h : Envelope K U A f g)
    (hB : ∀ y ∈ K, ∀ z v, U y (z + v) + U y (z - v) ≤ 2 * U y z + B * dotProduct v v)
    (x v : E) : f (x + v) + f (x - v) ≤ 2 * f x + B * dotProduct v v := by
  have h1 : (f (x + v) + f (x - v) - B * dotProduct v v) / 2 ≤ f x := by
    refine h.maximal x (_, (1/2:ℝ) • (g (x + v) + g (x - v))) ?_
    intro y hy t
    have h2 := h.below (x + v) y hy t
    have h3 := h.below (x - v) y hy t
    rw [add_right_comm x v t] at h2
    rw [show x - v + t = x + t - v by abel] at h3
    simp only [smul_dotProduct, smul_eq_mul, add_dotProduct] at h2 h3 ⊢
    linarith only [h2, h3, hB y hy (x + t) v]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Potential
end
