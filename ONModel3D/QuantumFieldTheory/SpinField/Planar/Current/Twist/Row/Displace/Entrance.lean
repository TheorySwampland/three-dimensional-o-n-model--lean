module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Mean

/-! Stop an ordinary bridge on its first entrance to an intact
region. The possible destinations may be selected at that time
without looking at the remaining path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Bridge
open scoped ENNReal Classical

variable {I E : Type} (D G : I → I → Prop) (U : I → Prop)

/-- The visited point is strictly earlier than the first hit
of the destination's enlarged cell. -/
def Early (b : I) (w : List I) : Prop :=
  ∃ u j v, w = u ++ j :: v ∧ (∀ i ∈ u, ¬ D b i) ∧ ¬ D b j ∧ G b j

def event (b : I) (w : List I) : ℝ≥0∞ := if Early D G b w then 1 else 0

def Gate (j b : I) : Prop := (∀ i, D b i → U i) ∧ ¬ D b j ∧ G b j

def first (b : I) : List I → ℝ≥0∞
  | [] => 0
  | j :: _ => if Gate D G U j b then 1 else 0

theorem allowed (b : I) (p : Entry U) (v : List I) :
    first D G U b (p.val.2::v) ≤ event D G b (Cut.word p v) := by
  rw [first]
  split
  · rename_i h
    have he : Early D G b (Cut.word p v) :=
      ⟨p.val.1,p.val.2,v,rfl,fun i hi hd => p.property.2.1 i hi (h.1 i hd),h.2⟩
    rw [event,ite_eq_left he]
  exact zero_le

variable [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) {q : I → ℝ} {a : I}

theorem row_one (hq : 0 ≤ q) (a : I) (T : Finset I) :
    row g q a T (fun _ _ => 1) = ENNReal.ofReal (∑ b ∈ T, response g q a b) := by
  rw [row,ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..)]
  exact Finset.sum_congr rfl fun b _ => by simp only [tested,one_mul,ordinary_total g hq]

theorem first_lower (hq : 0 ≤ q) (a : I) {T C : Finset I} (ht : T ⊆ C)
    (h : ∀ b ∈ T, Gate D G U a b) :
    ENNReal.ofReal (∑ b ∈ T, response g q a b) ≤ row g q a C (first D G U) := by
  rw [← row_one g hq, row,row]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset ht)
  refine Finset.sum_le_sum fun b hb => ?_
  rw [tested_cons,tested_cons]
  exact tsum_le_tsum fun w => by rw [first,ite_eq_left (h b hb)]

variable {U}

theorem compare (hq : 0 ≤ q) (ha : ¬ U a) (T C : Finset I) (ht : ∀ i ∈ T, U i)
    {k : ℝ} (hk : 0 < k)
    (h : ∀ j r, Entered g q U j r → ∃ B ⊆ C, (∀ b ∈ B, Gate D G U j b) ∧
      k * (∑ b ∈ T, response g r j b) ≤ ∑ b ∈ B, response g r j b) :
    ENNReal.ofReal (k * ∑ b ∈ T, response g q a b) ≤ row g q a C (event D G) := by
  have hk' := (ENNReal.ofReal_pos.mpr hk).ne'
  have he : ∀ j r, Entered g q U j r →
      row g r j T (fun _ _ => 1) ≤ (ENNReal.ofReal k)⁻¹ * row g r j C (first D G U) := by
    intro j r hr
    obtain ⟨B,hB,hg,hd⟩ := h j r hr
    rw [← ENNReal.mul_le_iff_le_inv hk' ENNReal.ofReal_ne_top,row_one g hr.nonnegative,
      ← ENNReal.ofReal_mul hk.le]
    exact (ENNReal.ofReal_le_ofReal hd).trans
      (first_lower D G U g hr.nonnegative j hB hg)
  rw [ENNReal.ofReal_mul hk.le,← row_one g hq,ENNReal.mul_le_iff_le_inv hk' ENNReal.ofReal_ne_top]
  exact row_compare g hq ha T C ht (fun _ _ => 1) (fun _ _ => 1) (event D G) (first D G U) (fun _ => 1) _
    (fun _ _ _ _ => (one_mul _).symm)
    (fun b _ p v => (one_mul _).le.trans (allowed D G U b p v)) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
