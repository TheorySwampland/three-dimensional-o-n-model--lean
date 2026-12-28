module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Sites
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Rotation.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Separate
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Volume

/-! Disjoint pairs of ordinary words are paid for by the two
remaining-graph terms of one four-point function. Both pairings
are summed over the same box, including all coincident endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge Record.Contact
open Planar.IntegerCharge.Exponent.Floor (disjointMass separate)
open scoped Classical ENNReal

variable {β : ℝ} {j N : ℕ}

def miss (u v : Leg N) : ℕ := if ∀ x ∈ u.2, x ∉ v.2 then 1 else 0

def meet (u v : Leg N) : ℕ := if (common u v).Nonempty then 1 else 0

theorem miss_meet (u v : Leg N) : miss u v + meet u v = 1 := by
  have he : (common u v).Nonempty ↔ ¬ ∀ x ∈ u.2, x ∉ v.2 := by
    constructor
    · rintro ⟨z,hz⟩ hn
      obtain ⟨hu,hv⟩ := Finset.mem_inter.mp hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hv
      have h : y = x := Subtype.ext he
      exact hn x (List.mem_toFinset.mp hx) (h ▸ List.mem_toFinset.mp hy)
    · intro h
      push Not at h
      obtain ⟨x,hx,hy⟩ := h
      exact ⟨x.val,Finset.mem_inter.mpr
        ⟨Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hx,rfl⟩,
          Finset.mem_image.mpr ⟨x,List.mem_toFinset.mpr hy,rfl⟩⟩⟩
  by_cases h : ∀ x ∈ u.2, x ∉ v.2
  · rw [miss,meet,ite_eq_left h,ite_eq_right (fun hm => he.mp hm h),add_zero]
  · rw [miss,meet,ite_eq_right h,ite_eq_left (he.mpr h),zero_add]

private def vacant (hb : 0 ≤ β) (N : ℕ) (a b c d : Site) : ℝ≥0∞ :=
  ∑' w : List ↥(box N), ∑' z : List ↥(box N), if ∀ x ∈ w, x ∉ z then
    word hb N (a,b) w * word hb N (c,d) z else 0

private theorem vacant_eq (hb : 0 ≤ β) (a b c d : ↥(box N)) :
    vacant hb N a.val b.val c.val d.val =
      disjointMass (freeGraph hb (box N)) a b c d := by
  simp only [vacant,word,dite_eq_left (And.intro a.property b.property),
    dite_eq_left (And.intro c.property d.property),disjointMass]
  refine tsum_congr fun w => tsum_congr fun z => ?_
  split_ifs <;> rfl

private theorem vacant_add (hb : 0 ≤ β) {a b c d : Site} (ha : a ∈ box N)
    (hb' : b ∈ box N) (hc : c ∈ box N) (hd : d ∈ box N) :
    vacant hb N a b c d + vacant hb N a d c b ≤
      ENNReal.ofReal (fourPoint (XY.freeState β) a c b d) := by
  let G := freeGraph hb (box N)
  let p : ↥(box N) := ⟨a,ha⟩
  let q : ↥(box N) := ⟨b,hb'⟩
  let r : ↥(box N) := ⟨c,hc⟩
  let s : ↥(box N) := ⟨d,hd⟩
  refine le_trans (add_le_add (vacant_eq hb p q r s).le (vacant_eq hb p s r q).le) ?_
  refine (add_le_add (separate G p q r s) (separate G p s r q)).trans ?_
  rw [← ENNReal.ofReal_add (integral_nonneg fun _ => response_nonneg ..)
    (integral_nonneg fun _ => response_nonneg ..),← Chain.Adaptive.pair_follow G zero_le_one]
  exact ENNReal.ofReal_le_ofReal (Arrival.four_le_free hb p r q s)

private theorem vacant_sum (hb : 0 ≤ β) (j N : ℕ) :
    pair hb j (miss (N := N)) =
      ∑ a ∈ box (2^j), ∑ c ∈ box (2^j), ∑ b ∈ box (2^j), ∑ d ∈ box (2^j),
        vacant hb N a b c d := by
  rw [pair,tsum_prod',tsum_eq_sum (s := window j)]
  · rw [window,Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm (f := fun c b => ∑ d ∈ box (2^j), vacant hb N a b c d)]
    refine Finset.sum_congr rfl fun b hbb => ?_
    have h1 : (a,b) ∈ window j := Finset.mem_product.mpr ⟨ha,hbb⟩
    simp_rw [tsum_prod' (f := fun v : Leg N => _)]
    rw [tsum_comm,tsum_eq_sum (s := window j)]
    · rw [window,Finset.sum_product]
      refine Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl fun d hd => ?_
      have h2 : (c,d) ∈ window j := Finset.mem_product.mpr ⟨hc,hd⟩
      simp only [Record.Contact.weight,ite_eq_left h1,ite_eq_left h2,vacant,miss,Nat.cast_ite,
        Nat.cast_one,Nat.cast_zero,ite_mul,one_mul,zero_mul]
    · intro e he
      simp [Record.Contact.weight,he]
  · intro e he
    simp [Record.Contact.weight,he]

theorem disjoint_bound (hb : 0 ≤ β) (hN : box (2^j) ⊆ box N) :
    2 * (pair hb j (miss (N := N))).toReal ≤
      ∫ σ, ‖Charge.total (2^j) σ‖ ^ 4 ∂(XY.freeState β).toMeasure := by
  rw [← Charge.sum_fourPoint,two_mul,
    ← ENNReal.toReal_add (pair_finite hb j (show Bounded (miss (N := N)) from
        ⟨1,fun u v => by unfold miss; split <;> decide⟩))
      (pair_finite hb j ⟨1,fun u v => by unfold miss; split <;> decide⟩)]
  refine (ENNReal.toReal_mono (ENNReal.ofReal_ne_top (r :=
      ∑ a ∈ box (2^j), ∑ c ∈ box (2^j), ∑ b ∈ box (2^j), ∑ d ∈ box (2^j),
        fourPoint (XY.freeState β) a c b d)) ?_).trans_eq
    (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => fourPoint_nonneg hb ..))
  rw [vacant_sum,← Finset.sum_add_distrib]
  have hn (a c b d : Site) := fourPoint_nonneg hb a c b d
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn ..)]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [← Finset.sum_add_distrib,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn ..)]
  refine Finset.sum_le_sum fun c hc => ?_
  have he := Finset.sum_comm (s := box (2^j)) (t := box (2^j))
    (f := fun b d => vacant hb N a b c d)
  conv_lhs => rhs; rw [he]
  rw [← Finset.sum_add_distrib,ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => Finset.sum_nonneg fun _ _ => hn ..)]
  refine Finset.sum_le_sum fun b hbb => ?_
  rw [← Finset.sum_add_distrib,ENNReal.ofReal_sum_of_nonneg (fun _ _ => hn ..)]
  exact Finset.sum_le_sum fun d hd => vacant_add hb (hN ha) (hN hbb) (hN hc) (hN hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
end
