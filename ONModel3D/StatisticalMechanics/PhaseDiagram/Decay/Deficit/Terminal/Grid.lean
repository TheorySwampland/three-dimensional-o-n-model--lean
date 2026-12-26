module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Close.Slab

/-! Spatial and temporal meshes for a terminal order, slow/junction.md. The use of a real
mesh before rounding the mirror avoids a separate small-gap case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset

variable {A s w X y : ℝ} {r R : ℕ}

/-- The number of mesh cells needed for an interval of length at most twice the radius. -/
def count (X : ℝ) : ℕ := ⌊2*X⌋₊ + 1

theorem count_le (hX : 1 ≤ X) : (count X : ℝ) ≤ 3 * X := by
  unfold count
  push_cast
  linarith [Nat.floor_le (show 0 ≤ 2 * X by linarith)]

theorem mesh (hX : 0 < X) (hR : 0 < R) (hy : 0 ≤ y) (hy' : y ≤ 2 * R) :
    ∃ k < count X, (k:ℝ) * (R/X) ≤ y ∧ y < (k+1:ℝ) * (R/X) := by
  have hr : (0:ℝ) < R := Nat.cast_pos.mpr hR
  have hx : 0 < R / X := div_pos hr hX
  refine ⟨⌊y / (R/X)⌋₊, Nat.lt_succ_of_le (Nat.floor_mono ((div_le_iff₀ hx).mpr ?_)),
    (le_div_iff₀ hx).mp (Nat.floor_le (by positivity)),
    (div_lt_iff₀ hx).mp (Nat.lt_floor_add_one _)⟩
  exact hy'.trans_eq (by field_simp)

theorem last_ge (hA : 0 ≤ A) (hr : lastOrder A R ≤ r) : (R:ℝ) ≤ (r:ℝ) ^ (A+1) := by
  have hl : (R:ℝ)^(1/(A+1)) ≤ r := (Nat.le_ceil _).trans (Nat.cast_le.mpr hr)
  refine le_trans (le_of_eq ?_) (Real.rpow_le_rpow (by positivity) hl (by linarith : 0 ≤ A+1))
  rw [← Real.rpow_mul (Nat.cast_nonneg R),one_div,inv_mul_cancel₀ (by linarith),Real.rpow_one]

/-- The mirror assigned to the mesh cell of the least coordinate. -/
def plane (A : ℝ) (R r k : ℕ) : ℤ :=
  if r < lastOrder A R then ⌊(k:ℝ) * (gap A R r/32) - gap A R r/8⌋ else k

def scale (A : ℝ) (r : ℕ) : ℝ := 32 * (r:ℝ)^(A+1)

theorem scale_ge (hA : 0 ≤ A) (hr : 1 ≤ r) : 1 ≤ scale A r := by
  have he := Real.one_le_rpow (show (1:ℝ) ≤ r by exact_mod_cast hr) (by linarith : 0 ≤ A+1)
  unfold scale
  linarith

theorem gap_nonneg (A : ℝ) (R r : ℕ) : 0 ≤ gap A R r := by
  unfold gap
  split <;> positivity

theorem choose_plane (hA : 0 ≤ A) (hR : 0 < R) (hr : 1 ≤ r) (y : ℤ)
    (hy : 0 < y) (hy' : y ≤ R) :
    ∃ k < count (scale A r),
      let p := plane A R r k
      (p:ℝ) + gap A R r/16 ≤ y ∧
        (r < lastOrder A R → p < y) ∧ (y:ℝ) ≤ p + gap A R r/4 + 2 ∧
          ∀ t : ℤ, (t:ℝ) + gap A R r/2 ≤ y → t ≤ p := by
  have hyr : (0:ℝ) < y := by exact_mod_cast hy
  have hyR : (y:ℝ) ≤ R := by exact_mod_cast hy'
  have hrr : (0:ℝ) < r := Nat.cast_pos.mpr hr
  by_cases h : r < lastOrder A R
  · have hq : 0 < gap A R r := by rw [gap,ite_eq_left h]; positivity
    obtain ⟨k,hk,h₁,h₂⟩ := mesh (zero_lt_one.trans_le (scale_ge hA hr)) hR hyr.le (by linarith)
    have he : (R:ℝ) / scale A r = gap A R r / 32 := by
      rw [scale,gap,ite_eq_left h,Real.rpow_neg hrr.le]
      ring
    rw [he] at h₁ h₂
    refine ⟨k,hk,?_⟩
    simp only [plane,ite_eq_left h]
    have hf := Int.floor_le ((k:ℝ) * (gap A R r/32) - gap A R r/8)
    have hf' := Int.lt_floor_add_one ((k:ℝ) * (gap A R r/32) - gap A R r/8)
    refine ⟨by linarith, fun _ => ?_, by linarith, fun t ht => Int.le_floor.mpr (by linarith)⟩
    exact Int.cast_lt (R := ℝ) |>.mp (by linarith)
  · have hy₀ : (y.toNat:ℤ) = y := Int.toNat_of_nonneg hy.le
    have hy₁ : (y.toNat:ℝ) = y := by exact_mod_cast hy₀
    have hle : y.toNat ≤ ⌊2*scale A r⌋₊ := by
      apply Nat.le_floor
      rw [hy₁,scale]
      linarith [last_ge hA (le_of_not_gt h)]
    refine ⟨y.toNat, Nat.lt_succ_of_le hle,?_⟩
    simp [plane,h,hy₀,gap]

/-- A possible mirror for this slab and order. -/
def Possible (S : Finset Site) (A : ℝ) (R r : ℕ) (p : ℤ) : Prop :=
  ∃ x : ↥S, (p:ℝ) + gap A R r / 16 ≤ x.val 0 ∧
    (r < lastOrder A R → p < x.val 0) ∧ (x.val 0 : ℝ) ≤ p + gap A R r / 4 + 2

open scoped Classical

def planes (S : Finset Site) (A : ℝ) (R r : ℕ) : Finset ℤ :=
  ((range (count (scale A r))).image (plane A R r)).filter (Possible S A R r)

theorem possible_of_mem {S : Finset Site} {p : ℤ} (hp : p ∈ planes S A R r) :
    Possible S A R r p := (mem_filter.mp hp).2

theorem count_planes (S : Finset Site) (hA : 0 ≤ A) (hr : 1 ≤ r) :
    (#(planes S A R r) : ℝ) ≤ 96 * (r:ℝ) ^ (A+1) := by
  have h : #(planes S A R r) ≤ count (scale A r) :=
    (card_filter_le _ _).trans (card_image_le.trans_eq (card_range _))
  refine (Nat.cast_le.mpr h).trans ((count_le (scale_ge hA hr)).trans_eq ?_)
  unfold scale
  ring

theorem groups (hA : 0 ≤ A) (hR : 0 < R) (hr : 1 ≤ r) (x : Fin r → ↥(slab s w R)) :
    ∃ p ∈ planes (slab s w R) A R r, Group A R p x ∧
      ∀ t : ℤ, (∀ a, (t:ℝ) + gap A R r/2 ≤ (x a).val 0) → t ≤ p := by
  let i : Fin r := ⟨0,hr⟩
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun a => (x a).val 0) ⟨i,mem_univ _⟩
  have hy := mem_slab.mp (x a).property
  obtain ⟨k,hk,h₁,h₂,h₃,ht⟩ := choose_plane hA hR hr _ hy.2.1 (hy.1 0).2
  exact ⟨plane A R r k,mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩,
    x a,h₁,h₂,h₃⟩,⟨fun b => h₁.trans (Int.cast_le.mpr (ha b (mem_univ _))),
      fun h b => (h₂ h).trans_le (ha b (mem_univ _)),a,h₃⟩,fun t h => ht t (h a)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
