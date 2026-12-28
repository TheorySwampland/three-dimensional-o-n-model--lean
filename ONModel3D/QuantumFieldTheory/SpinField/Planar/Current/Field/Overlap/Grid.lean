module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Sample

/-! A deterministic subdivision with a cost independent of the
subdivision parameter. Only separated alternating tuples enter
the inhomogeneous term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open NonGaussian
open scoped Classical

variable {J Γ : Type} [Fintype J] {m p l L : ℕ} {B : Finset Site} {o : Site}

def childPrice (p : ℕ) := (2*(p:ℝ))^p

def tuplePrice (m p : ℕ) := (2:ℝ)^p * Fintype.card (Fin m ↪ Fin p)

def total (w : Site → J → ℝ) (B : Finset Site) := ∑ x ∈ B, ∑ i, w x i

theorem total_nonneg {w : Site → J → ℝ} (hw : ∀ x ∈ B, ∀ i, 0 ≤ w x i) :
    0 ≤ total w B := Finset.sum_nonneg fun x hx => Finset.sum_nonneg fun i _ => hw x hx i

theorem sumVisits_nonneg (w : Site → J → ℝ) (a : Site → J → Mark Γ)
    (hw : ∀ x ∈ B, ∀ i, 0 ≤ w x i) (l m : ℕ) : 0 ≤ sumVisits w a B l m :=
  Finset.sum_nonneg fun t _ => ite_nonneg (Finset.sum_nonneg fun u _ => ite_nonneg
    (Finset.prod_nonneg fun i _ => hw _ (t i).property (u i)) le_rfl) le_rfl

theorem grid (hmp : m ≤ p) (he : CanExtract m p) (hl : 1 ≤ l)
    (hB : B ⊆ Encounter.cube o (3*(L*l))) (w : Site → J → ℝ) (a : Site → J → Mark Γ)
    (hw : ∀ x ∈ B, ∀ i, 0 ≤ w x i) (hm : 0 < m) :
    total w B ^ m ≤
      childPrice p * (∑ i : Fin 3 → Fin (3*L), total w (NearLeg.window B o l i) ^ m) +
      tuplePrice m p * sumVisits w a B l m := by
  have hf (x) (hx : x ∈ B) : 0 ≤ ∑ i, w x i := Finset.sum_nonneg fun _ _ => hw _ hx _
  have hs (i : Fin 3 → Fin (3*L)) : NearLeg.window B o l i ⊆ B := Finset.inter_subset_left
  have hn (i : Fin 3 → Fin (3*L)) : 0 ≤ total w (NearLeg.window B o l i) :=
    total_nonneg fun x hx => hw x (hs i hx)
  have ht (i : Fin 3 → Fin (3*L)) : total w (NearLeg.window B o l i) ≤ total w B :=
    Finset.sum_le_sum_of_subset_of_nonneg (hs i) (fun x hx _ => hf x hx)
  rcases (total_nonneg hw).eq_or_lt with hz|hp
  · rw [← hz,zero_pow hm.ne']
    exact add_nonneg (mul_nonneg (by unfold childPrice; positivity)
      (Finset.sum_nonneg fun i _ => pow_nonneg (hn i) _))
      (mul_nonneg (by unfold tuplePrice; positivity) (sumVisits_nonneg w a hw l m))
  apply le_of_mul_le_mul_right _ (pow_pos hp (p-m))
  rw [← pow_add,Nat.add_sub_of_le hmp,add_mul,mul_assoc (childPrice p),Finset.sum_mul]
  refine (NearLeg.grid_step hf hl hB p).trans (add_le_add
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)) ?_)
  · change total w (NearLeg.window B o l i) ^ p ≤ _
    rw [show p = m + (p-m) from (Nat.add_sub_of_le hmp).symm,pow_add]
    rw [Nat.add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hn i) (ht i) _) (pow_nonneg (hn i) _)
  · exact (mul_le_mul_of_nonneg_left (tuple_extraction he w a B l hw)
      (by positivity : (0:ℝ) ≤ 2^p)).trans_eq (by unfold tuplePrice total; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
