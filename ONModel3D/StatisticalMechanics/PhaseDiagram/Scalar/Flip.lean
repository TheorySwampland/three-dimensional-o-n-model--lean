module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.BinaryTone
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Cluster
import Mathlib.Tactic.Linarith

/-! At fixed open edges, reverse the signs on all components disjoint from
the exterior. This preserves the colouring weight in scalar-variance/finite.md (4)–(5). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (BoxConfig)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin

variable {l : ℕ} {β : ℝ}

theorem constant.atom_eq_one {o : Bits l} {η : BoxConfig l} (h : constant o η)
    {x : Site} (hx : x ∈ component o) : monomial (atom l x) η = 1 := by
  obtain ⟨y, hy, hr⟩ := hx
  have hstep (u v : Site) (huv : (graph (edges o)).Adj u v) :
      monomial (atom l u) η * monomial (atom l v) η = 1 := by
    obtain ⟨e, ⟨he, ho⟩, hxy⟩ := graph_adj.mp huv
    have ht := h ⟨e, he⟩ ho
    rw [term, monomial_add] at ht
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ht
    · exact (mul_comm ..).trans ht
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rw [atom, dite_eq_right (show y ∉ box l from hy), monomial_zero]
  | @tail u v _ huv ih =>
    have hs := hstep u v huv
    rwa [ih, one_mul] at hs

private noncomputable def flip (o : Bits l) : BoxConfig l :=
  fun x => if x.val ∈ component o then true else false

private theorem atom_flip (o : Bits l) (x : Site) :
    monomial (atom l x) (flip o) = if x ∈ component o then 1 else -1 := by
  by_cases hx : x ∈ box l
  · rw [mono_atom hx]
    by_cases h : x ∈ component o <;> simp [flip, sign, h]
  · have h : x ∈ component o := ⟨x, hx, .rfl⟩
    rw [atom, dite_eq_right hx, monomial_zero, ite_eq_left h]

private theorem constant_flip (o : Bits l) : constant o (flip o) := by
  intro e he
  have hadj : (graph (edges o)).Adj e.val.1 (target e.val) :=
    graph_mem_iff.mpr (mem_edges.mpr he)
  have hi : e.val.1 ∈ component o ↔ target e.val ∈ component o := by
    constructor
    · rintro ⟨y, hy, hr⟩
      exact ⟨y, hy, hr.trans hadj.reachable⟩
    · rintro ⟨y, hy, hr⟩
      exact ⟨y, hy, hr.trans hadj.symm.reachable⟩
  rw [term, monomial_add, atom_flip, atom_flip, propext hi]
  split <;> norm_num

private theorem tone_flip (β : ℝ) (o : Bits l) (p : Index l) (η : BoxConfig l) :
    tone β o p (multiplySpins (flip o) η) = tone β o p η := by
  have h : constant o (multiplySpins (flip o) η) ↔ constant o η := by
    unfold constant
    exact forall_congr' fun e => forall_congr' fun he => by
      rw [monomial_multiply, constant_flip o e he, one_mul]
  rw [tone_eq, tone_eq, propext h]

theorem tone_mean (β : ℝ) (o : Bits l) (p : Index l) (x : Site) :
    (∑ η, monomial (atom l x) η * tone β o p η) =
      if x ∈ component o then ∑ η, tone β o p η else 0 := by
  by_cases hx : x ∈ component o
  · rw [ite_eq_left hx]
    refine Finset.sum_congr rfl fun η _ => ?_
    by_cases hc : constant o η
    · rw [hc.atom_eq_one hx, one_mul]
    · rw [tone_eq, ite_eq_right hc, mul_zero]
  rw [ite_eq_right hx]
  let f (η : BoxConfig l) := monomial (atom l x) η * tone β o p η
  have hs : -(∑ η, f η) = ∑ η, f η := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_bijective (multiplySpins (flip o)) (multiplySpins_involutive _).bijective
      _ _ fun η => ?_
    unfold f
    rw [tone_flip, monomial_multiply, atom_flip, ite_eq_right hx, neg_one_mul, neg_mul]
  change (∑ η, f η) = 0
  linarith only [hs]

private theorem half_weight {A : Type} [Fintype A] (w s : A → ℝ) (f : A → A)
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

theorem tone_avoid (hb : 0 ≤ β) (o : Bits l) (p : Index l) (U : Finset Site)
    (hd : Disjoint (component o) (U : Set Site)) :
    (∑ η, tone β o p η) ≤
      2 * ∑ η with (∑ x ∈ U, monomial (atom l x) η) ≤ 0, tone β o p η := by
  let s (η : BoxConfig l) := ∑ x ∈ U, monomial (atom l x) η
  have hs (η : BoxConfig l) : s (multiplySpins (flip o) η) = -s η := by
    unfold s
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hn : x ∉ component o := fun h => Set.disjoint_left.mp hd h hx
    rw [monomial_multiply, atom_flip, ite_eq_right hn, neg_one_mul]
  exact half_weight (tone β o p) s (multiplySpins (flip o))
    (multiplySpins_involutive _).bijective (tone_nonneg hb o p) (tone_flip β o p) hs

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Binary
