module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Far

/-! Layer differences of an even kernel, reconnect/prefix.md after (6) and
before (7): absolute summability over the transverse plane and the bound of the
flux by the constant of the kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step)
open Radial (rad slice flux)

/-- An even kernel with an inverse first power at distance `d` and second
differences with an inverse cube. -/
structure Far (κ : Site → ℝ) (A : ℝ) (d : ℕ) : Prop where
  nonneg : 0 ≤ A
  scale : 0 < d
  even : ∀ x, κ (Function.update x 0 (-x 0)) = κ x
  value : ∀ x, d ≤ rad x → |κ x| ≤ A / rad x
  curve : ∀ x k, 16*d ≤ rad x → |κ (x + step k) - 2 * κ x + κ (x - step k)| ≤ A / (rad x : ℝ)^3

variable {κ : Site → ℝ} {A : ℝ} {d : ℕ}

theorem rad_slice (n : ℕ) (y : ℤ × ℤ) : rad (slice n y) = max n (wide y) := by
  simp [rad,slice,wide,Fin.univ_succ]

/-- The square of the transverse plane. -/
def sheet (n : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(n:ℤ)) n ×ˢ Finset.Icc (-(n:ℤ)) n

theorem mem_sheet {n : ℕ} {y : ℤ × ℤ} : y ∈ sheet n ↔ wide y ≤ n := by
  simp only [sheet,Finset.mem_product,Finset.mem_Icc,wide]
  omega

theorem card_sheet (n : ℕ) : ((sheet n).card : ℝ) = (2*n+1)^2 := by
  rw [sheet,Finset.card_product,Int.card_Icc]
  have h : ((n:ℤ) + 1 - -(n:ℤ)).toNat = 2*n+1 := by omega
  rw [h]
  push_cast
  ring

namespace Far

theorem layer_step (h : Far κ A d) {y : ℤ × ℤ} (hy : 16*d ≤ wide y) (n : ℕ) :
    |κ (slice (n+1) y) - κ (slice n y)| ≤ (n+1) * (A / (wide y : ℝ)^3) := by
  have hw : (0:ℝ) < wide y := by exact_mod_cast (by have := h.scale; omega : 0 < wide y)
  have hc (n : ℕ) : |κ (slice n y + step 0) - 2 * κ (slice n y) + κ (slice n y - step 0)| ≤
      A / (wide y : ℝ)^3 := by
    have hr : wide y ≤ rad (slice n y) := by rw [rad_slice]; exact le_max_right _ _
    refine (h.curve (slice n y) 0 (hy.trans hr)).trans ?_
    have := h.nonneg
    gcongr
  have hp (n : ℕ) : slice n y + step 0 = slice (n+1) y := by
    ext k; fin_cases k <;> simp [slice,step]
  have hm (n : ℕ) : slice (n+1) y - step 0 = slice n y := by
    ext k; fin_cases k <;> simp [slice,step]
  induction n with
  | zero =>
    have h0 : κ (slice 0 y - step 0) = κ (slice 1 y) := by
      rw [← h.even (slice 1 y)]
      congr 1
      ext k; fin_cases k <;> simp [slice,step]
    have h1 := hc 0
    rw [hp,h0,zero_add] at h1
    have h2 : κ (slice 1 y) - 2 * κ (slice 0 y) + κ (slice 1 y) =
        2 * (κ (slice 1 y) - κ (slice 0 y)) := by ring
    rw [h2,abs_mul,abs_two] at h1
    have h3 := abs_nonneg (κ (slice 1 y) - κ (slice 0 y))
    simp only [zero_add,Nat.cast_zero,one_mul]
    linarith
  | succ n ih =>
    have h1 := hc (n+1)
    rw [hp,hm] at h1
    have h2 : κ (slice (n+1+1) y) - κ (slice (n+1) y) =
        (κ (slice (n+1+1) y) - 2 * κ (slice (n+1) y) + κ (slice n y)) +
          (κ (slice (n+1) y) - κ (slice n y)) := by ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    push_cast
    linarith

theorem layer_span (h : Far κ A d) {y : ℤ × ℤ} (hy : 16*d ≤ wide y) (n j : ℕ) :
    |κ (slice n y) - κ (slice (n+j) y)| ≤ ((n+j : ℕ) : ℝ)^2 * (A / (wide y : ℝ)^3) := by
  have hq : 0 ≤ A / (wide y : ℝ)^3 := div_nonneg h.nonneg (by positivity)
  induction j with
  | zero => simp only [add_zero,sub_self,abs_zero]; positivity
  | succ j ih =>
    have h1 := h.layer_step hy (n+j)
    rw [abs_sub_comm] at h1
    have h2 := abs_sub_le (κ (slice n y)) (κ (slice (n+j) y)) (κ (slice (n+j+1) y))
    rw [← add_assoc]
    refine h2.trans ((add_le_add ih h1).trans ?_)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hq
    push_cast
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n),(Nat.cast_nonneg j : (0:ℝ) ≤ j)]

/-- The layer differences are dominated by a finite part and a tail. -/
theorem layer_bound (h : Far κ A d) (n j : ℕ) {N : ℕ} (hN : 16*d ≤ N) {b : ℝ}
    (hb : ∀ y ∈ sheet N, |κ (slice n y) - κ (slice (n+j) y)| ≤ b) :
    Summable (fun y => κ (slice n y) - κ (slice (n+j) y)) ∧
      |∑' y, (κ (slice n y) - κ (slice (n+j) y))| ≤
        (2*N+1)^2 * b + ((n+j : ℕ) : ℝ)^2 * A * (8 / N) := by
  classical
  have hN0 : 0 < N := lt_of_lt_of_le (by have := h.scale; omega) hN
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 (mem_sheet.mpr (by simp [wide])))
  obtain ⟨ht,htb⟩ := tail_summable hN0
  have hf : HasSum (fun y => if y ∈ sheet N then b else 0) ((2*N+1)^2 * b) := by
    have h0 : HasSum (fun y => if y ∈ sheet N then b else 0)
        (∑ y ∈ sheet N, if y ∈ sheet N then b else 0) :=
      hasSum_sum_of_ne_finset_zero fun y hy => by simp [hy]
    have h1 : (∑ y ∈ sheet N, if y ∈ sheet N then b else 0) = (2*N+1)^2 * b := by
      rw [Finset.sum_congr rfl fun y hy => ite_eq_left hy,Finset.sum_const,nsmul_eq_mul,
        card_sheet]
    rwa [h1] at h0
  have hle (y : ℤ × ℤ) : |κ (slice n y) - κ (slice (n+j) y)| ≤
      (if y ∈ sheet N then b else 0) + ((n+j : ℕ) : ℝ)^2 * A * tail N y := by
    by_cases hy : y ∈ sheet N
    · have h1 : tail N y = 0 := by
        rw [tail,ite_eq_right (not_lt.mpr (mem_sheet.mp hy))]
      simp only [hy,ite_true,h1,mul_zero,add_zero]
      exact hb y hy
    · have h1 : N < wide y := not_le.mp fun hl => hy (mem_sheet.mpr hl)
      simp only [hy,ite_false,zero_add,tail,h1,ite_true]
      exact (h.layer_span (hN.trans h1.le) n j).trans_eq (by ring)
  have hs := hf.summable.add (ht.mul_left (((n+j : ℕ) : ℝ)^2 * A))
  have h2 : Summable fun y => κ (slice n y) - κ (slice (n+j) y) :=
    Summable.of_norm_bounded hs hle
  refine ⟨h2,?_⟩
  refine (norm_tsum_le_tsum_norm h2.norm).trans ((h2.norm.tsum_le_tsum hle hs).trans ?_)
  rw [hf.summable.tsum_add (ht.mul_left _),hf.tsum_eq,tsum_mul_left]
  have := h.nonneg
  gcongr

theorem layer_summable (h : Far κ A d) (n j : ℕ) :
    Summable fun y => κ (slice n y) - κ (slice (n+j) y) := by
  refine (h.layer_bound n j le_rfl
    (b := ∑ y ∈ sheet (16*d), |κ (slice n y) - κ (slice (n+j) y)|) fun y hy => ?_).1
  exact Finset.single_le_sum (f := fun y => |κ (slice n y) - κ (slice (n+j) y)|)
    (fun _ _ => abs_nonneg _) hy

/-- The flux is bounded by the constant of the kernel. -/
theorem flux_bound (h : Far κ A d) {l : ℕ} (hl : d ≤ 2^l) : |flux κ l| ≤ 2200 * A := by
  set L := 2^l
  have hL : 0 < L := by positivity
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hL1 : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hA := h.nonneg
  have hv (n : ℕ) (hn : L ≤ n) (y : ℤ × ℤ) : |κ (slice n y)| ≤ A / L := by
    have hr : L ≤ rad (slice n y) := by rw [rad_slice]; exact hn.trans (le_max_left _ _)
    refine (h.value _ (hl.trans hr)).trans ?_
    gcongr
  have h1 := (h.layer_bound L L (N := 16*L) (by omega) (b := 2*(A/L)) fun y _ =>
    (abs_sub _ _).trans (by linarith [hv L le_rfl y,hv (L+L) (by omega) y])).2
  have he : 2^(l+1) = L + L := by rw [pow_succ,mul_two]
  rw [flux,he,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^l)]
  have hc : ((2:ℝ)^l) = L := by simp [L]
  rw [hc,div_le_iff₀ hL0]
  refine h1.trans ?_
  push_cast
  have h2 : (2*(16*(L:ℝ))+1)^2 * (2*(A/L)) ≤ (33*(L:ℝ))^2 * (2*(A/L)) := by gcongr; linarith
  have h3 : (33*(L:ℝ))^2 * (2*(A/L)) = 2178 * A * L := by field_simp; ring
  have h4 : ((L:ℝ)+L)^2 * A * (8/(16*L)) = 2 * A * L := by field_simp; ring
  nlinarith [mul_nonneg hA hL0.le]

end Far

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
