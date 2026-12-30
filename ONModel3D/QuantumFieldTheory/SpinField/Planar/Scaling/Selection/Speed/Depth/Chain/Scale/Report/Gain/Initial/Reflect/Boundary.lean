module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Clump.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one summation boundary for two records. Each obstructed
radius would supply a bad site separated from all the other choices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset
open scoped Classical

/-- Fewer than K sites can be separated at distance D. -/
def Sparse (K : ℕ) (D : ℝ) (S : Finset Site) : Prop :=
  ¬ ∃ Q : Finset Site, Q ⊆ S ∧ Q.card = K ∧
    (Q : Set Site).Pairwise (fun x y => D ≤ dist x y)

variable {K B : ℕ} {D : ℝ} {S S' : Finset Site}

theorem Sparse.mono (h : Sparse K D S) (hs : S' ⊆ S) : Sparse K D S' := by
  rintro ⟨Q, hQ, hcard, hsep⟩
  exact h ⟨Q, hQ.trans hs, hcard, hsep⟩

private theorem sparse_card (h : Sparse K D S) {Q : Finset Site}
    (hsep : (Q : Set Site).Pairwise (fun x y => D ≤ dist x y)) :
    (Q ∩ S).card ≤ K := by
  by_contra! hn
  obtain ⟨P, hP, hc⟩ := exists_subset_card_eq hn.le
  exact h ⟨P, hP.trans inter_subset_right, hc, fun _ hx _ hy hxy =>
    hsep (mem_inter.mp (hP hx)).1 (mem_inter.mp (hP hy)).1 hxy⟩

private theorem sparse_union (h : Sparse K D S) (h' : Sparse K D S') {Q : Finset Site}
    (hs : Q ⊆ S ∪ S') (hsep : (Q : Set Site).Pairwise (fun x y => D ≤ dist x y)) :
    Q.card ≤ 2 * K := by
  have hm : Q ⊆ (Q ∩ S) ∪ (Q ∩ S') := by
    intro x hx
    rw [mem_union]
    exact (mem_union.mp (hs hx)).imp (fun e => mem_inter.mpr ⟨hx, e⟩)
      (fun e => mem_inter.mpr ⟨hx, e⟩)
  rw [two_mul]
  exact (card_le_card hm).trans ((card_union_le _ _).trans
    (Nat.add_le_add (sparse_card h hsep) (sparse_card h' hsep)))

/-- The inner margin of this box contains no site of either set. -/
theorem common_radius (h : Sparse K D S) (h' : Sparse K D S') (hD : 0 < D)
    (hB : D ≤ (B : ℝ)) (a : ℕ) :
    ∃ n : ℕ, a ≤ n ∧ n ≤ a + 2 * B * (2 * K) ∧
      ∀ x ∈ S ∪ S', x ∈ box n → ‖x‖ + (B : ℝ) ≤ (n : ℝ) := by
  let n (i : Fin (2 * K + 1)) := a + 2 * B * i.val
  by_contra! hn
  have hp (i : Fin (2 * K + 1)) : ∃ x ∈ S ∪ S', x ∈ box (n i) ∧
      (n i : ℝ) < ‖x‖ + (B : ℝ) :=
    hn (n i) (Nat.le_add_right _ _) (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ i.isLt)) _)
  choose x hx hm hw using hp
  have hdist (i j : Fin (2 * K + 1)) (hij : i < j) : D ≤ dist (x i) (x j) := by
    have hn' : n i + 2 * B ≤ n j := by
      dsimp only [n]
      rw [add_assoc, ← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (show i.val + 1 ≤ j.val from hij)) _
    have hr : (n i : ℝ) + 2 * (B : ℝ) ≤ (n j : ℝ) := by exact_mod_cast hn'
    have ht := dist_triangle (x j) (x i) 0
    rw [dist_zero_right, dist_zero_right, dist_comm (x j)] at ht
    linarith only [hr, ht, hw j, Critical.mem_box_norm.mp (hm i), hB]
  have hpair : Pairwise fun i j => D ≤ dist (x i) (x j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with e | e
    · exact hdist i j e
    rw [dist_comm]
    exact hdist j i e
  have hinj : Function.Injective x := by
    intro i j he
    by_contra hij
    have ht : D ≤ dist (x i) (x j) := hpair hij
    rw [he, dist_self] at ht
    exact hD.not_ge ht
  let Q := univ.image x
  have hs : Q ⊆ S ∪ S' := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact hx i
  have hsep : (Q : Set Site).Pairwise (fun u v => D ≤ dist u v) := by
    intro u hu v hv hne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hu
    obtain ⟨j, _, rfl⟩ := mem_image.mp hv
    exact hpair (fun e => hne (congrArg x e))
  have hc := sparse_union h h' hs hsep
  rw [show Q = univ.image x from rfl, card_image_of_injective _ hinj, card_univ,
    Fintype.card_fin] at hc
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
