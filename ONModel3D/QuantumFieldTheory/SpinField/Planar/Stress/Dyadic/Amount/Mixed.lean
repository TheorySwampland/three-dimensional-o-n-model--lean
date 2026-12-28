module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.ShortBound

/-!
# Polynomial cost of the change in the mixed derivatives

This is an estimate at a single realization of a plan. The common error
E may still depend on all of the random heights. Only pair and triangle
measurements are used.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open NonGaussian

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ) (ω : Sample) (k : Label)

def NearBound (S : Finset Label) (i : ↥S) (E : ℝ) : Prop :=
  ∀ n : ℕ, n = 2 ∨ n = 3 →
    Trim.ShortBound (N.row W ν r ω k S i) (N.subrow W ν r ω k S i)
      (N.includeFocus ω S i) ν (N.depth k.1) n E

def FarBound (i : ↥(N.patch ω k)) (E : ℝ) : Prop :=
  ∀ n : ℕ, n = 2 ∨ n = 3 →
    Trim.ShortBound (N.row W ν r ω k (N.enlarged ω k) (N.oldEntry ω k i))
      (N.row W ν r ω k (N.patch ω k) i) (N.oldEntry ω k) ν (N.depth k.1) n E

/-- Each row is tested through its local subtable at short distances,
or directly against its companion after deletion at long distances. -/
structure MixedBound (E : ℝ) : Prop where
  nonneg : 0 ≤ E
  large : ∀ i : ↥(N.enlarged ω k), i.val ∈ N.cut ω k →
    N.NearBound W ν r ω k (N.enlarged ω k) i E
  patch : ∀ i : ↥(N.patch ω k), i.val ∈ N.cut ω k →
    N.NearBound W ν r ω k (N.patch ω k) i E
  distant : ∀ i : ↥(N.patch ω k), i.val ∉ N.cut ω k → N.FarBound W ν r ω k i E

def patchCapacity (k : ℕ) : ℝ := capacity k * 5 ^ 3

theorem patchCapacity_pos (k : ℕ) : 0 < patchCapacity k :=
  mul_pos (capacity_pos _) (by norm_num)

def scalePrice (k : ℕ) : ℝ := 4096 * 54 * patchCapacity k ^ 3

def splitPrice (k : ℕ) : ℝ := 2 * patchCapacity k * scalePrice k

theorem scalePrice_pos (k : ℕ) : 0 < scalePrice k :=
  mul_pos (by norm_num) (pow_pos (patchCapacity_pos _) _)

theorem splitPrice_pos (k : ℕ) : 0 < splitPrice k :=
  mul_pos (mul_pos two_pos (patchCapacity_pos _)) (scalePrice_pos _)

variable {ν r ω k} {S : Finset Label} {E : ℝ}

private theorem count_price {I : Type} [Fintype I] {D : ℝ} (hI : Grid.dimension I ≤ D) :
    Chain.tupleCount I 2 + Chain.tupleCount I 3 ≤ 54 * D ^ 3 := by
  have hD := (Grid.one_le_dimension I).trans hI
  have he : (Fintype.card I : ℝ) ≤ D := by
    simp only [Grid.dimension,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_ofNat] at hI
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) he 2
  have h₃ := pow_le_pow_left₀ (Nat.cast_nonneg _) he 3
  have hh : D ^ 2 ≤ D ^ 3 := pow_le_pow_right₀ hD (by decide : 2 ≤ 3)
  norm_num [Chain.tupleCount,Nat.factorial]
  linarith

private theorem row_price (hc : N.Comparable) (hs : S ⊆ N.enlarged ω k) (hE : 0 ≤ E) :
    4096 * N.depth k.1 ^ 3 * ((Chain.tupleCount ↥S 2 + Chain.tupleCount ↥S 3) * E) ≤
      scalePrice N.k * N.depth k.1 ^ 12 * E := by
  have hm := N.depth_one k.1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (count_price (N.patch_dimension hc hs)) hE) (by positivity :
      0 ≤ 4096 * N.depth k.1 ^ 3)).trans_eq ?_
  unfold scalePrice patchCapacity
  ring

theorem discrepancy_le (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (hs : S ⊆ N.enlarged ω k) (i : ↥S) (hE : 0 ≤ E)
    (h : N.NearBound W ν r ω k S i E) :
    N.discrepancy W ν p r ω k S i ≤ scalePrice N.k * N.depth k.1 ^ 12 * E := by
  have ht := (N.row_trim W ν r ω k S i).mono (show N.depth k.1 ≤ 100 * N.depth k.1 by
    linarith [N.depth_one k.1])
  have hT := Trim.integrableTable (N.row_regular W hν hc r ω k S i)
    (rate_pos W _) (budget_one W _)
  have hU := Trim.integrableTable
    (N.row_regular W hν hc r ω k (N.focus ω S i) (N.own ω S i))
    (rate_pos W _) (budget_one W _)
  exact (ht.short_root p hT hU (N.row_zero W ν r ω k S i) (N.depth_one k.1) hE
    (h 2 (Or.inl rfl)) (h 3 (Or.inr rfl))).trans
    (N.row_price hc (Finset.inter_subset_left.trans hs) hE)

theorem farError_le (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (i : ↥(N.patch ω k)) (hi : i.val ∉ N.cut ω k)
    (hE : 0 ≤ E) (h : N.FarBound W ν r ω k i E) :
    N.farError W ν p r ω k i ≤ scalePrice N.k * N.depth k.1 ^ 12 * E := by
  have ht := (N.far_trim W ν r ω k i hi).mono (show N.depth k.1 ≤ 100 * N.depth k.1 by
    linarith [N.depth_one k.1])
  have hT := Trim.integrableTable
    (N.row_regular W hν hc r ω k (N.enlarged ω k) (N.oldEntry ω k i))
    (rate_pos W _) (budget_one W _)
  have hU := Trim.integrableTable (N.row_regular W hν hc r ω k (N.patch ω k) i)
    (rate_pos W _) (budget_one W _)
  exact (ht.short_root p hT hU (N.row_zero W ν r ω k _ _) (N.depth_one k.1) hE
    (h 2 (Or.inl rfl)) (h 3 (Or.inr rfl))).trans
    (N.row_price hc (Finset.subset_insert k (N.patch ω k)) hE)

theorem oldCost_le (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (h : N.MixedBound W ν r ω k E) (i : ↥(N.patch ω k)) :
    N.oldCost W ν p r ω k i ≤ 2 * (scalePrice N.k * N.depth k.1 ^ 12 * E) := by
  unfold oldCost
  by_cases hi : i.val ∈ N.cut ω k
  · rw [ite_eq_left hi,two_mul]
    exact add_le_add (N.discrepancy_le W hν hc p (Finset.Subset.refl _)
      (N.oldEntry ω k i) h.nonneg (h.large _ hi))
      (N.discrepancy_le W hν hc p (Finset.subset_insert _ _) i h.nonneg (h.patch i hi))
  · rw [ite_eq_right hi]
    have hp := scalePrice_pos N.k
    have he := h.nonneg
    exact (N.farError_le W hν hc p i hi he (h.distant i hi)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem splitCost_le (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (h : N.MixedBound W ν r ω k E) :
    N.splitCost W ν p r ω k ≤ splitPrice N.k * N.depth k.1 ^ 15 * E := by
  let B := scalePrice N.k * N.depth k.1 ^ 12 * E
  have he := h.nonneg
  have hp := scalePrice_pos N.k
  have hb : 0 ≤ B := by unfold B; positivity
  have hd : Grid.dimension ↥(N.patch ω k) ≤ patchCapacity N.k * N.depth k.1 ^ 3 :=
    N.patch_dimension hc (Finset.subset_insert k _)
  have hi := N.discrepancy_le W hν hc p (Finset.Subset.refl (N.enlarged ω k))
    (N.insertEquiv ω k none) he (h.large _ (N.cut_self ω k))
  have hj := Finset.sum_le_card_nsmul Finset.univ _ (2 * B)
    (fun i _ => N.oldCost_le W hν hc p h i)
  unfold splitCost
  refine (mul_le_mul_of_nonneg_left (add_le_add hi hj) zero_le_two).trans ?_
  rw [Finset.card_univ,nsmul_eq_mul]
  refine le_trans ?_ (le_trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd hb) zero_le_two) ?_)
  · simp only [Grid.dimension,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
      Nat.cast_ofNat,B]
    exact le_of_eq (by ring)
  · unfold splitPrice B
    exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
