module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Switch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Budget
import Mathlib.Tactic.Positivity

/-! A local weight can touch at most one gap. Assign all such weights
to the gap they touch, retaining the remote terms in every deletion.
A single-sample real conditional product estimate at each gap suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield

open Finset PowerSeries Real
open scoped Classical

variable {Ω B U V I A : Type} {s : Finset Ω} {q : Ω → ℝ}
    {b : Ω → B} {u : Ω → U} {v : Ω → V}
    {S : Finset I} {T : Finset A} {F : A → Ω → Direction} {tag : A → Option I}
    {k : ℕ} {δ K H : ℝ}

def batch (T : Finset A) (tag : A → Option I) (F : A → Ω → Direction)
    (i : Option I) (x : Ω) : Direction :=
  ∏ a ∈ T with tag a = i, F a x

def retain (S : Finset I) (T : Finset A) (tag : A → Option I)
    (F : A → Ω → Direction) (J : Finset I) :=
  weight S (fun i => batch T tag F (some i)) (batch T tag F none) J

theorem retain_eq (S : Finset I) (T : Finset A) (tag : A → Option I)
    (F : A → Ω → Direction) (J : Finset I) :
    retain S T tag F J = fun x =>
      ∏ a ∈ T with tag a ∈ (S \ J).insertNone, F a x := by
  funext x
  rw [← prod_fiberwise_eq_prod_filter, prod_insertNone]
  rfl

/-- One cut per gap. The reference law r is an ordinary real law on
the same finite carrier, and may depend on the cut. -/
def Layout (s : Finset Ω) (q : Ω → ℝ) (b : Ω → B) (u : Ω → U) (v : Ω → V)
    (S : Finset I) (T : Finset A) (tag : A → Option I) (F : A → Ω → Direction)
    (δ : ℝ) : Prop :=
  (∀ a ∈ T, tag a ∈ S.insertNone) ∧
  ∀ i ∈ S, ∃ (σ : Ω → Ω → Ω) (r : Ω → ℝ), Switch s b σ ∧
    (∀ x ∈ s, ∀ y ∈ s, b x = b y → u (σ x y) = u y) ∧
    (∀ x ∈ s, ∀ y ∈ s, b x = b y → v (σ x y) = v x) ∧
    Preserved s b σ r ∧ (∀ x ∈ s, 0 ≤ r x) ∧
    (∀ x ∈ s, mass s q b x = mass s r b x) ∧ (∑ x ∈ s, |q x-r x| ≤ δ) ∧
    ∀ a ∈ T, tag a ≠ some i → Preserved s b σ (F a)

theorem Layout.full (h : Layout s q b u v S T tag F δ) :
    retain S T tag F ∅ = fun x => ∏ a ∈ T, F a x := by
  rw [retain_eq, sdiff_empty, filter_true_of_mem h.1]

theorem Layout.cut (h : Layout s q b u v S T tag F δ) (hq : ∀ x ∈ s, 0 ≤ q x)
    {J : Finset I} (hj : J ⊆ S) (hn : J.Nonempty) :
    ∃ σ : Ω → Ω → Ω, Cut s b u v σ (retain S T tag F J) ∧ mix s q b σ (4*δ) := by
  obtain ⟨i, hi⟩ := hn
  obtain ⟨σ,r,hσ,hu,hv,hp,hr,hm,hd,hf⟩ := h.2 i (hj hi)
  refine ⟨σ, ⟨fun x hx y hy _ => hσ.base x hx y hy, hu, hv, ?_⟩, hσ.mix hp hq hr hm hd⟩
  change Preserved s b σ (retain S T tag F J)
  rw [retain_eq]
  refine Preserved.prod (F := F) fun a ha => ?_
  obtain ⟨hat,ha⟩ := mem_filter.mp ha
  refine hf a hat fun he => ?_
  rw [he] at ha
  exact (mem_sdiff.mp (some_mem_insertNone.mp ha)).2 hi

/-- The factor in front depends only on the number of candidate gaps.
The cutoff H is free, even when the local weights are unbounded. -/
theorem Layout.bound (h : Layout s q b u v S T tag F δ)
    (hq : ∀ x ∈ s, 0 ≤ q x) (hk : k < S.card) (hH : 0 < H) (hd : 0 ≤ δ)
    (hm : ∑ x ∈ s, q x ≤ K)
    (hf : ∀ a ∈ T, ∀ x ∈ s, constantCoeff (F a x) = 1)
    (he : ∀ a ∈ T, ∑ x ∈ s, q x * testNorm k 1 (F a x)^(k*4) ≤ K) :
    ∑ x ∈ s, q x * |coeff k (defect b u v s q (fun y => ∏ a ∈ T, F a y) x)| ≤
      (2:ℝ)^S.card * (H * (4*δ) + 8 * (((T.card+1:ℝ)^(k*4+1) * K) * exp 1 ^ 4) / H) := by
  have hK := (sum_nonneg hq).trans hm
  rw [← h.full]
  refine separation (F := fun i => batch T tag F (some i)) (G := batch T tag F none)
    hq hk ?_ hH (by positivity) (by positivity) (fun _ hj hn => h.cut hq hj hn) ?_
  · intro i _ x hx
    rw [batch, map_prod]
    exact prod_eq_one fun a ha => hf a (mem_filter.mp ha).1 x hx
  intro J _ _
  change (∑ x ∈ s, q x * testNorm k 1 (retain S T tag F J x)^4) ≤ _
  rw [retain_eq]
  refine (product_moment (k := k) (p := 4) (F := F) hq hm (fun a ha => hf a
    (mem_filter.mp ha).1) (fun a ha => he a (mem_filter.mp ha).1)).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hK) (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add (Nat.cast_le.mpr (card_filter_le _ _)) le_rfl) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield
