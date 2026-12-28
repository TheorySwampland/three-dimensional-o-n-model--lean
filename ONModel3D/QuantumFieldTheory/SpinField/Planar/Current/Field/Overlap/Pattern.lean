module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap.Grid

/-! Local weights on ordered pairs of segments, without sampling
simplex coordinates. At distinct sites all products below use at most
one local moment per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap

open NonGaussian
open scoped Classical

structure Pattern (V : Type) where
  Strand : Type
  Slot : Type
  [finite : Fintype Slot]
  mark : Slot → Mark Strand
  weight : V → Slot → ℝ
  nonneg : ∀ x i, 0 ≤ weight x i
  bounded : ∀ x, ∑ i, weight x i ≤ 1

attribute [instance] Pattern.finite

namespace Pattern

variable {V : Type} (P : Pattern V) {m p l L : ℕ} {F : Finset Site} {o : Site}

def site (x : V) := ∑ i, P.weight x i

theorem site_nonneg (x : V) : 0 ≤ P.site x := Finset.sum_nonneg fun i _ => P.nonneg x i

theorem site_le (x : V) : P.site x ≤ 1 := P.bounded x

def region (π : Site → V) (F : Finset Site) := ∑ x ∈ F, P.site (π x)

theorem region_nonneg (π : Site → V) (F : Finset Site) : 0 ≤ P.region π F :=
  Finset.sum_nonneg fun _ _ => P.site_nonneg _

theorem region_le (π : Site → V) (F : Finset Site) : P.region π F ≤ F.card := by
  simpa only [region,nsmul_eq_mul,mul_one] using
    Finset.sum_le_card_nsmul F (fun x => P.site (π x)) 1 (fun _ _ => P.site_le _)

def product (x : Fin m → V) :=
  ∑ t : Fin m → P.Slot, if alternating (P.mark ∘ t) then ∏ i, P.weight (x i) (t i) else 0

theorem product_nonneg (x : Fin m → V) : 0 ≤ P.product x :=
  Finset.sum_nonneg fun _ _ => ite_nonneg (Finset.prod_nonneg fun _ _ => P.nonneg _ _) le_rfl

theorem product_le (x : Fin m → V) : P.product x ≤ 1 := by
  calc
    _ ≤ ∑ t : Fin m → P.Slot, ∏ i, P.weight (x i) (t i) := by
      refine Finset.sum_le_sum fun _ _ => ?_
      split
      · exact le_rfl
      exact Finset.prod_nonneg fun _ _ => P.nonneg _ _
    _ = ∏ i, P.site (x i) := by
      simpa only [site,Fintype.piFinset_univ] using
        (Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset P.Slot))
          (fun i j => P.weight (x i) j)).symm
    _ ≤ 1 := Finset.prod_le_one₀ (fun _ _ => P.site_nonneg _) fun _ _ => P.site_le _

def kept (π : Site → V) (l : ℕ) (x : Fin m → F) :=
  if NearLeg.separated l x then P.product (fun j => π (x j).val) else 0

theorem grid_le (π : Site → V) (hmp : m ≤ p) (he : CanExtract m p) (hl : 1 ≤ l)
    (hf : F ⊆ Encounter.cube o (3*(L*l))) (hm : 0 < m) :
    P.region π F ^ m ≤
      childPrice p * (∑ i : Fin 3 → Fin (3*L), P.region π (NearLeg.window F o l i) ^ m) +
      tuplePrice m p * ∑ t : Fin m → F, P.kept π l t :=
  grid hmp he hl hf (fun x => P.weight (π x)) (fun _ => P.mark)
    (fun _ _ => P.nonneg _) hm

end Pattern
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Overlap
end
