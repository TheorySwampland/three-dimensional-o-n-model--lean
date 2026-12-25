module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial.Excess

/-! Dyadic shells of the lattice, sums over all sites bounded shell by shell,
and the size of the inserted kernel on a shell, arrival/radial.md (7). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial

open Infrared (step)

/-- The sites whose largest coordinate lies in `[2 ^ h, 2 ^ (h+1))`. -/
def shell (h : ℕ) : Finset Site :=
  (box (2^(h+1))).filter fun x => 2^h ≤ rad x ∧ rad x < 2^(h+1)

theorem mem_shell {h : ℕ} {x : Site} : x ∈ shell h ↔ 2^h ≤ rad x ∧ rad x < 2^(h+1) := by
  simp only [shell, Finset.mem_filter, mem_box_iff]
  exact ⟨fun hx => hx.2, fun hx => ⟨hx.2.le, hx⟩⟩

theorem card_shell (h : ℕ) : ((shell h).card : ℝ) ≤ 125 * 8^h := by
  have h1 : ((shell h).card : ℝ) ≤ (box (2^(h+1))).card := by
    exact_mod_cast Finset.card_filter_le _ _
  refine h1.trans ?_
  rw [card_box]
  push_cast
  have h2 : (1:ℝ) ≤ 2^h := one_le_pow₀ one_le_two
  calc (2*(2:ℝ)^(h+1)+1)^3 ≤ (5*2^h)^3 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        rw [pow_succ]
        linarith
    _ = 125 * 8^h := by
        rw [mul_pow, ← pow_mul, mul_comm h 3, pow_mul]
        norm_num

theorem mem_shell_log {x : Site} (hx : x ≠ 0) : x ∈ shell (Nat.log 2 (rad x)) :=
  mem_shell.mpr ⟨Nat.pow_log_le_self 2 (mt rad_eq_zero.mp hx),
    Nat.lt_pow_succ_log_self one_lt_two _⟩

theorem log_shell {h : ℕ} {x : Site} (hx : x ∈ shell h) : Nat.log 2 (rad x) = h :=
  Nat.log_eq_of_pow_le_of_lt_pow (mem_shell.mp hx).1 (mem_shell.mp hx).2

/-- Bounds on all shells give a bound of the whole sum. -/
theorem shell_sum {f : Site → ℝ} {b : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (h0 : f 0 = 0)
    (hb : Summable b) (h : ∀ n, ∑ x ∈ shell n, f x ≤ b n) :
    Summable f ∧ ∑' x, f x ≤ ∑' n, b n := by
  classical
  have hb0 (n : ℕ) : 0 ≤ b n := (Finset.sum_nonneg fun x _ => hf x).trans (h n)
  have hs (S : Finset Site) : ∑ x ∈ S, f x ≤ ∑' n, b n := by
    let I := S.image fun x => Nat.log 2 (rad x)
    calc ∑ x ∈ S, f x ≤ ∑ x ∈ I.biUnion shell, f x := by
          rw [← Finset.sum_filter_add_sum_filter_not S (· ≠ 0)]
          have hz : ∑ x ∈ S with ¬ x ≠ 0, f x = 0 := Finset.sum_eq_zero fun x hx => by
            rw [not_not.mp (Finset.mem_filter.mp hx).2, h0]
          rw [hz, add_zero]
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hf x
          obtain ⟨hx1,hx2⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hx1,mem_shell_log hx2⟩
      _ ≤ ∑ n ∈ I, ∑ x ∈ shell n, f x := (Finset.sum_biUnion fun a _ b _ hab =>
          Finset.disjoint_left.mpr fun x ha hb => hab ((log_shell ha).symm.trans (log_shell hb))).le
      _ ≤ ∑ n ∈ I, b n := Finset.sum_le_sum fun n _ => h n
      _ ≤ ∑' n, b n := hb.sum_le_tsum I fun n _ => hb0 n
  have hsum := summable_of_sum_le hf hs
  exact ⟨hsum,hsum.tsum_le_of_sum_le hs⟩

/-- A path of unit steps inside a cube. -/
theorem path {f : Site → ℝ} {y : Site} {r : ℕ} {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ w k, rad (w - y) ≤ r → |f (w + step k) - f w| ≤ b) :
    ∀ z, rad z ≤ r → |f (y + z) - f y| ≤ 3 * rad z * b := by
  have key : ∀ n : ℕ, ∀ z : Site, ∑ k, (z k).natAbs = n → rad z ≤ r →
      |f (y + z) - f y| ≤ n * b := by
    intro n
    induction n with
    | zero =>
      intro z hz _
      have : z = 0 := funext fun k => Int.natAbs_eq_zero.mp
        ((Finset.sum_eq_zero_iff.mp hz) k (Finset.mem_univ k))
      simp [this]
    | succ n ih =>
      intro z hz hr
      obtain ⟨k,-,hk⟩ : ∃ k ∈ Finset.univ, (z k).natAbs ≠ 0 :=
        Finset.exists_ne_zero_of_sum_ne_zero (by omega)
      have hcoord (z' : Site) (hz' : ∀ m, m ≠ k → z' m = z m)
          (hk' : (z' k).natAbs + 1 = (z k).natAbs) :
          ∑ m, (z' m).natAbs = n ∧ rad z' ≤ r := by
        have hsum := Finset.add_sum_erase Finset.univ (fun m => (z m).natAbs) (Finset.mem_univ k)
        have hsum' := Finset.add_sum_erase Finset.univ (fun m => (z' m).natAbs) (Finset.mem_univ k)
        have he : ∑ m ∈ Finset.univ.erase k, (z' m).natAbs =
            ∑ m ∈ Finset.univ.erase k, (z m).natAbs :=
          Finset.sum_congr rfl fun m hm => by rw [hz' m (Finset.ne_of_mem_erase hm)]
        refine ⟨by omega, rad_le_iff.mpr fun m => ?_⟩
        by_cases hm : m = k
        · have := natAbs_le_rad z k
          rw [hm]
          omega
        · rw [hz' m hm]
          exact (natAbs_le_rad z m).trans hr
      push_cast
      rcases lt_or_gt_of_ne (Int.natAbs_ne_zero.mp hk) with hneg | hpos
      · obtain ⟨h1,h2⟩ := hcoord (z + step k) (fun m hm => by simp [step_apply, hm])
          (by simp only [Pi.add_apply, step_apply, ite_true]; omega)
        have h3 := hb (y + z) k (by simpa using hr)
        have h4 := ih _ h1 h2
        rw [← add_assoc] at h4
        have := abs_sub_le (f (y+z)) (f (y+z+step k)) (f y)
        rw [abs_sub_comm] at h3
        linarith
      · obtain ⟨h1,h2⟩ := hcoord (z - step k) (fun m hm => by simp [step_apply, hm])
          (by simp only [Pi.sub_apply, step_apply, ite_true]; omega)
        have h3 := hb (y + (z - step k)) k (by simpa using h2)
        have h4 := ih _ h1 h2
        rw [show y + (z - step k) + step k = y + z by abel] at h3
        have := abs_sub_le (f (y+z)) (f (y+(z-step k))) (f y)
        linarith
  intro z hz
  refine (key _ z rfl hz).trans (mul_le_mul_of_nonneg_right ?_ hb0)
  have : ∑ k, (z k).natAbs ≤ 3 * rad z := by
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun k _ => natAbs_le_rad z k
  exact_mod_cast this

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Radial
end
