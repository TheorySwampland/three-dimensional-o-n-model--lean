module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Absorb
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Face
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.First

/-! The dyadic marks of the ladder, positive/ladder.md and positive/controller.md. Their
actual widths cost a fixed multiple of the dyadic widths, also in the finest cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Finset Schatten Ladder
open scoped Classical

/-- A cell at a level whose number of cells does not exceed the number of heights. -/
abbrev Tag (R : ℕ) := Label (Nat.log 2 (R+1))

/-- In the unmarked block the constant term is also present. -/
abbrev Mark (R : ℕ) := Option (Tag R)

variable {R : ℕ} {s w : ℝ}

namespace Tag

def region (s w : ℝ) (I : Tag R) : Set ↥(slab s w R) :=
  {x | Cut.faceCell Cut.slabHeight I.1.val x = I.2}

theorem mem_region (I : Tag R) (x : ↥(slab s w R)) :
    x ∈ I.region s w ↔ Insert.dyadic R I.1.val (x.val 0).toNat = I.2.val :=
  Fin.ext_iff

theorem cell_count (I : Tag R) : 2^I.1.val ≤ R+1 :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_lt_succ I.1.isLt)).trans
    (Nat.pow_log_le_self 2 (Nat.succ_ne_zero _))

theorem width_div (I : Tag R) : I.width = 1 / 2^I.1.val := by
  rw [Label.width,div_pow,one_pow]

theorem width_floor (I : Tag R) : 1 ≤ I.width * (R+1) := by
  rw [I.width_div,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast I.cell_count

theorem dist {I : Tag R} {x y : ↥(slab s w R)} (hx : x ∈ I.region s w) (hy : y ∈ I.region s w) :
    (x.val 0 : ℝ) ≤ y.val 0 + I.width * (R+1) := by
  have h₁ := (I.mem_region _).mp hx
  have h₂ := (I.mem_region _).mp hy
  have h₃ : (x.val 0).toNat * 2^I.1.val ≤ (y.val 0).toNat * 2^I.1.val + (R+1) := by
    refine (Nat.lt_div_mul_add (Nat.succ_pos R) (a := (x.val 0).toNat * 2^I.1.val)).le.trans ?_
    rw [show _ / (R+1) = I.2.val from h₁,← h₂]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have h₄ : ((x.val 0).toNat : ℝ) * 2^I.1.val ≤ ((y.val 0).toNat : ℝ) * 2^I.1.val + (R+1) := by
    exact_mod_cast h₃
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (mem_slab.mp x.property).2.1.le,
      ← Int.cast_natCast (R := ℝ) (y.val 0).toNat,Int.toNat_of_nonneg (mem_slab.mp y.property).2.1.le] at h₄
  rw [I.width_div,one_div,← div_eq_inv_mul,← sub_le_iff_le_add',le_div_iff₀ (by positivity),sub_mul]
  linarith

/-- A containing interval, including the integer displacement at the left endpoint. -/
theorem within (hR : 0 < R) (s w : ℝ) (I : Tag R) :
    ∃ (t : ℤ) (u : ℝ), 1/R ≤ u ∧ u ≤ 1 ∧ u ≤ 4 * I.width ∧ I.region s w ⊆ band _ t u R := by
  have h₁ : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h₂ : (0:ℝ) < R := by linarith
  have h₃ : 1 ≤ 2 * I.width * R := by
    nlinarith [I.width_floor,mul_le_mul_of_nonneg_left h₁ I.width_pos.le]
  by_cases hi : 1 ≤ 4 * I.width
  · refine ⟨0,1,(div_le_iff₀ h₂).mpr (by linarith),le_rfl,hi,fun x _ => ?_⟩
    refine ⟨(mem_slab.mp x.property).2.1,?_⟩
    rw [Int.cast_zero,zero_add,one_mul]
    exact_mod_cast ((mem_slab.mp x.property).1 0).2
  have hw : 1/(R:ℝ) ≤ 4 * I.width := (div_le_iff₀ h₂).mpr (by linarith)
  let X := univ.filter fun x : ↥(slab s w R) => x ∈ I.region s w
  by_cases hn : X.Nonempty
  · obtain ⟨y,hy,hmin⟩ := exists_min_image X (fun y => y.val 0) hn
    refine ⟨y.val 0 - 1,4 * I.width,hw,(not_le.mp hi).le,le_rfl,fun x hx => ?_⟩
    refine ⟨by have := hmin x (mem_filter.mpr ⟨mem_univ _,hx⟩); omega,?_⟩
    rw [Int.cast_sub,Int.cast_one]
    have h₄ := dist hx (mem_filter.mp hy).2
    have h₅ := mul_le_mul_of_nonneg_left h₁ I.width_pos.le
    linarith
  · exact ⟨0,4 * I.width,hw,(not_le.mp hi).le,le_rfl,fun x hx =>
      absurd ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩ hn⟩

end Tag

namespace Mark

def size (I : Mark R) : ℝ := I.elim 1 Label.width

def label (s w : ℝ) (I : Mark R) : Option (Set ↥(slab s w R)) := I.map (Tag.region s w)

theorem size_pos (I : Mark R) : 0 < I.size := by
  rcases I with _ | I
  exacts [one_pos,I.width_pos]

theorem size_le (I : Mark R) : I.size ≤ 1 := by
  rcases I with _ | I
  exacts [le_rfl,I.width_le]

theorem within (hR : 0 < R) (s w : ℝ) (I : Mark R) :
    ∃ (t : ℤ) (u : ℝ), 1/R ≤ u ∧ u ≤ 1 ∧ u ≤ 4 * I.size ∧ Within (I.label s w) t u R := by
  rcases I with _ | I
  · have h : (1:ℝ) ≤ R := by exact_mod_cast hR
    exact ⟨0,1,div_le_one (by linarith) |>.mpr h,le_rfl,by norm_num [size],⟨rfl,rfl⟩⟩
  · exact I.within hR s w

theorem sum_size (R : ℕ) {q : ℝ} (hq : 2 ≤ q) : ∑ I : Mark R, I.size ^ q ≤ 3 := by
  rw [Fintype.sum_option]
  change (1:ℝ) ^ q + ∑ I : Tag R, I.width ^ q ≤ 3
  rw [Real.one_rpow]
  linarith [Label.sum_width (Nat.log 2 (R+1)) hq]

end Mark

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
