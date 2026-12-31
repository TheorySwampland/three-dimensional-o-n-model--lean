module

public import ONModel3D.StatisticalMechanics.Susceptibility.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! A common magnetic normalization for all bounded multiples of the
observation radius. Only the sliding bound on the box susceptibility
and nonnegativity of the two-point function are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window

open PhaseDiagram QuantumFieldTheory.SpinField
open NonGaussian.Threshold (free_boundary twoPoint_nonneg one_le_boxSum boxSum_pos boxSum_scale)

def side (d R : ℕ) := (d + 1) * R

def size (d : ℕ) : ℝ := (2 * (d + 1 : ℝ) + 1)^3

def spread (d : ℕ) : ℝ := Critical.slidingConstant * (2 * (d + 1 : ℝ))^2

def scale (β : ℝ) (R k : ℕ) : ℝ := (boxSum (XY.freeState β) R / (R:ℝ)^3)^k

def factor (R k : ℕ) : ℝ := (((R:ℝ)^3)^2)^k

theorem size_pos (d : ℕ) : 0 < size d := by unfold size; positivity

theorem spread_pos (d : ℕ) : 0 < spread d :=
  mul_pos Critical.slidingConstant_pos (by positivity)

theorem factor_pos {R : ℕ} (hR : 0 < R) (k : ℕ) : 0 < factor R k := by
  unfold factor
  positivity

theorem card_lower (R : ℕ) : (R:ℝ)^3 ≤ (box R).card := by
  rw [Pressure.box_card]
  exact_mod_cast Nat.pow_le_pow_left (by omega : R ≤ 2*R+1) 3

theorem card_upper (d : ℕ) {R : ℕ} (hR : 0 < R) :
    ((box (side d R)).card : ℝ) ≤ size d * (R:ℝ)^3 := by
  rw [Pressure.box_card, side, size, ← mul_pow]
  push_cast
  apply pow_le_pow_left₀ (by positivity)
  have h : (1:ℝ) ≤ R := by exact_mod_cast hR
  linarith only [h]

theorem add_mem {x y : Site} {R d : ℕ} (hx : x ∈ box R) (hy : y ∈ box (side d R)) :
    x + y ∈ box (side (d+1) R) := by
  rw [Pressure.box_mem_iff] at hx hy ⊢
  intro j
  rw [Pi.add_apply, show side (d+1) R = side d R + R by simp [side, add_mul]]
  have := hx j
  have := hy j
  omega

private theorem sub_mem {x y : Site} {r : ℕ} (hx : x ∈ box r) (hy : y ∈ box r) :
    y-x ∈ box (r+r) := by
  rw [Pressure.box_mem_iff] at hx hy ⊢
  intro j
  rw [Pi.sub_apply]
  have := hx j
  have := hy j
  omega

variable {β : ℝ} [NonGaussian.IsBoundaryPhase β]

theorem scale_pos {R : ℕ} (hR : 0 < R) (k : ℕ) : 0 < scale β R k :=
  pow_pos (div_pos (boxSum_pos (free_boundary (β := β)) R) (by positivity)) _

theorem scale_lower {R : ℕ} (hR : 0 < R) (k : ℕ) :
    1 ≤ scale β R k * (R:ℝ)^(3*k) := by
  rw [scale, pow_mul, ← mul_pow, div_mul_cancel₀ _ (by positivity : (R:ℝ)^3 ≠ 0)]
  exact one_le_pow₀ (one_le_boxSum (free_boundary (β := β)) R)

theorem spread_le (d : ℕ) {R : ℕ} (hR : 0 < R) :
    boxSum (XY.freeState β) (side d R + side d R) ≤ spread d * boxSum (XY.freeState β) R := by
  have h₁ : R ≤ side d R + side d R := by unfold side; nlinarith
  have hpos := hR.trans_le h₁
  have h₂ := (div_le_iff₀ (by positivity : 0 < ((side d R + side d R : ℕ) : ℝ)^2)).mp
    (boxSum_scale (free_boundary (β := β)) hR h₁)
  refine h₂.trans_eq ?_
  change Critical.slidingConstant * (boxSum (XY.freeState β) R / (R:ℝ)^2) * _ = _
  unfold side spread
  push_cast
  field_simp
  ring

private theorem row_le (r : ℕ) (x : ↥(box r)) :
    ∑ y : ↥(box r), spinTwoPoint (XY.freeState β) (y.val - x.val) ≤
      boxSum (XY.freeState β) (r+r) := by
  let f (y : ↥(box r)) := y.val - x.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (sub_left_injective (b := x.val) h)
  have hsub : Finset.univ.image f ⊆ box (r+r) := by
    intro z hz
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hz
    exact sub_mem x.property y.property
  rw [boxSum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
    twoPoint_nonneg (free_boundary (β := β)) i)
  rw [Finset.sum_image hf.injOn]
  exact le_rfl

theorem pair_le (d : ℕ) {R : ℕ} (hR : 0 < R) :
    (∑ x : ↥(box (side d R)), ∑ y : ↥(box (side d R)),
      spinTwoPoint (XY.freeState β) (y.val - x.val)) ≤
      (size d * spread d) * ((R:ℝ)^3 * boxSum (XY.freeState β) R) := by
  refine (Finset.sum_le_sum fun x _ => (row_le (β := β) (side d R) x).trans
    (spread_le d hR)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (card_upper d hR) (mul_nonneg (spread_pos d).le
    (show 0 ≤ boxSum (XY.freeState β) R from (boxSum_pos (free_boundary (β := β)) R).le))).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Response.Window
end
