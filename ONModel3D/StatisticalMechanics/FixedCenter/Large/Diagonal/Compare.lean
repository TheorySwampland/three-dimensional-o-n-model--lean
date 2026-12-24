module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal.Outer

/-! Adding one excursion across every edge at a site to a word costs a constant
factor and a decrease of the radii at the site and its neighbours,
uniform-phase-diagram/arm/diagonal.md, (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal

open Function MeasureTheory

variable {V : Type} [Fintype V] [DecidableEq V] {B : V → V → ℝ} {g : V}

/-- The square of one charge. -/
def target (B : V → V → ℝ) (g i : V) : Field V := fun r => vacant B g (r + hop i g) ^ 2

/-- The reduced radii at a site and its neighbours. -/
def low (B : V → V → ℝ) (g i : V) : V → ℝ :=
  (near B g i).piecewise (fun _ => 1 / 2) (update 1 i (1 / 4))

/-- The constant of the comparison. -/
def share (d : ℕ) : ℝ := (9 / 128) ^ d / (16 * d.factorial)

theorem share_pos (d : ℕ) : 0 < share d := by
  unfold share
  positivity

theorem share_le (l : ℕ) {m d : ℕ} (hm : m ≤ d) :
    share d * ((1 / 32) ^ l / l.factorial) ≤
      (3 / 8) ^ m * ((3 / 8) ^ (l + m - 1) / (l + m - 1).factorial * (1 / 16)) := by
  have h1 : ((l + m - 1).factorial : ℝ) ≤ 2 ^ (l + m) * (l.factorial * m.factorial) := by
    have h2 : (l + m - 1).factorial ≤ (l + m).factorial := Nat.factorial_le (Nat.sub_le _ _)
    have h3 : (l + m).factorial = (l + m).choose l * (l.factorial * m.factorial) := by
      rw [← mul_assoc]
      have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right l m)
      rw [Nat.add_sub_cancel_left] at this
      exact this.symm
    have h4 : (l + m).choose l ≤ 2 ^ (l + m) := Nat.choose_le_two_pow _ _
    calc ((l + m - 1).factorial : ℝ) ≤ (l + m).factorial := Nat.cast_le.mpr h2
      _ = (l + m).choose l * (l.factorial * m.factorial) := by exact_mod_cast h3
      _ ≤ 2 ^ (l + m) * (l.factorial * m.factorial) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h4) (by positivity)
  have h5 : (3 / 8 : ℝ) ^ (l + m) ≤ (3 / 8) ^ (l + m - 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sub_le _ _)
  have h6 : (3 / 8 : ℝ) ^ (l + m) / (2 ^ (l + m) * (l.factorial * m.factorial)) ≤
      (3 / 8) ^ (l + m - 1) / (l + m - 1).factorial :=
    div_le_div₀ (by positivity) h5 (by positivity) h1
  have h7 : share d ≤ (9 / 128) ^ m / (16 * m.factorial) := by
    unfold share
    refine div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
      (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.factorial_le hm)) (by norm_num)
  have h8 : (1 / 32 : ℝ) ^ l ≤ (3 / 16) ^ l := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  calc share d * ((1 / 32) ^ l / l.factorial)
      ≤ (9 / 128) ^ m / (16 * m.factorial) * ((3 / 16) ^ l / l.factorial) :=
        mul_le_mul h7 (div_le_div_of_nonneg_right h8 (by positivity)) (by positivity)
          (by positivity)
    _ = (3 / 8) ^ m * ((3 / 8) ^ (l + m) / (2 ^ (l + m) * (l.factorial * m.factorial)) *
          (1 / 16)) := by
        rw [pow_add, pow_add, show (9 / 128 : ℝ) = 3 / 8 * (3 / 8) / 2 by norm_num,
          show (3 / 16 : ℝ) = 3 / 8 / 2 by norm_num, div_pow, div_pow, mul_pow]
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (by norm_num))
          (by positivity)

/-- A word with excursions at one site bounds the word without them at reduced radii. -/
theorem compare (hB : Coupling B) {i : V} {d : ℕ} (hd : (near B g i).card ≤ d)
    (t : V × V → ℕ) (r : V → ℤ) :
    share d * act (powers (leave t) t) (target B g i) r (low B g i) ≤
      act (remain B g (t + mark (ring B g i)) {i}) (goal B g i) r 1 := by
  let Y := near B g i
  let l := leave t i
  let n := l + Y.card - 1
  let R₀ : V → ℝ := Y.piecewise (fun _ => 1 / 2) 1
  have hi : i ∉ Y := self_not_near hB i
  have h1b : (1 : V → ℝ) ∈ box V := fun _ => ⟨zero_le_one, le_rfl⟩
  have hR₀ : R₀ ∈ box V := fun x => by
    by_cases hx : x ∈ Y
    · simp only [R₀, Finset.piecewise_eq_of_mem _ _ _ hx]
      exact ⟨by norm_num, by norm_num⟩
    · simp only [R₀, Finset.piecewise_eq_of_notMem _ _ _ hx]
      exact h1b x
  have hR₁ : R₀ i = 1 := Finset.piecewise_eq_of_notMem _ _ _ hi
  have hlow : low B g i = update R₀ i (1 / 4) := by
    funext x
    by_cases hx : x = i
    · subst hx
      rw [low, Finset.piecewise_eq_of_notMem _ _ _ hi, update_self, update_self]
    · rw [update_of_ne hx]
      by_cases hy : x ∈ Y
      · rw [low, Finset.piecewise_eq_of_mem _ _ _ hy]
        change (1 / 2 : ℝ) = (Y.piecewise (fun _ => 1 / 2) 1 : V → ℝ) x
        rw [Finset.piecewise_eq_of_mem _ _ _ hy]
      · rw [low, Finset.piecewise_eq_of_notMem _ _ _ hy, update_of_ne hx]
        change (1 : V → ℝ) x = (Y.piecewise (fun _ => 1 / 2) 1 : V → ℝ) x
        rw [Finset.piecewise_eq_of_notMem _ _ _ hy]
  have hT : IsPos (target B g i) := fun r R _ => sq_nonneg _
  have hT' : IsMono (target B g i) := fun r R hR Q hQ hle =>
    pow_le_pow_left₀ (isPos_vacant hB _ R hR) (isMono_vacant hB _ R hR Q hQ hle) 2
  let G := act (outer i t) (target B g i)
  have hG : IsPos G ∧ IsMono G := outer_mem_mono i t _ hT hT'
  let φ : Field V := fun _ => ⟨fun R => R i ^ 4, (continuous_apply i).pow 4⟩
  have hgoal : goal B g i = φ * freeze i (1 / 2) 0 (target B g i) := by
    funext r
    ext R
    change R i ^ 4 * vacant B g (r + hop i g) _ ^ 2 = R i ^ 4 * vacant B g (r + 0 + hop i g) _ ^ 2
    rw [add_zero]
  have hφ : ∀ x, x ≠ i → FreeOf x φ := fun x hx => ⟨fun _ _ => rfl, fun _ R s => by
    change update R x s i ^ 4 = R i ^ 4
    rw [update_of_ne hx.symm]⟩
  let W := act (outer i t) (goal B g i)
  have hW (r : V → ℤ) (R : V → ℝ) : W r R = R i ^ 4 * G r (update R i (R i * (1 / 2))) := by
    change act (outer i t) (goal B g i) r R = _
    rw [hgoal, act_outer_freeze i t (1 / 2) φ _ hφ fun _ _ => rfl]
    change R i ^ 4 * G (r + 0) _ = _
    rw [add_zero]
  have hb {R : V → ℝ} (hR : R ∈ box V) : R i * (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hR i).1 (by norm_num), by linarith only [(hR i).1, (hR i).2]⟩
  have hWp : IsPos W := fun r R hR => by
    rw [hW]
    exact mul_nonneg (pow_nonneg (hR i).1 4) (hG.1 r _ (update_box hR i (hb hR)))
  have hWm : IsMono W := fun r R hR Q hQ hle => by
    rw [hW, hW]
    exact mul_le_mul (pow_le_pow_left₀ (hR i).1 (hle i) 4)
      (hG.2 r _ (update_box hR i (hb hR)) _ (update_box hQ i (hb hQ))
        (update_le_update_iff.mpr ⟨mul_le_mul_of_nonneg_right (hle i) (by norm_num),
          fun y _ => hle y⟩)) (hG.1 r _ (update_box hR i (hb hR))) (pow_nonneg (hQ i).1 4)
  let g₀ := G r (low B g i)
  have hlb : low B g i ∈ box V := by
    rw [hlow]
    exact update_box hR₀ i ⟨by norm_num, by norm_num⟩
  -- the reduced side
  have h1 : act (powers (leave t) t) (target B g i) r (low B g i) ≤
      (1 / 32) ^ l / l.factorial * g₀ := by
    rw [powers_outer, act_mul]
    have h2 := rad_pow_le i (F := G) (r := r) (R := low B g i) (c := g₀) (fun s hs hs' =>
      (hG.2 r _ (update_box hlb i ⟨hs, hs'.trans (hlb i).2⟩) _ hlb (by
        nth_rewrite 2 [← update_eq_self i (low B g i)]
        exact update_le_update_iff.mpr ⟨hs', fun _ _ => le_rfl⟩))) l (low B g i i) (hlb i).1 le_rfl
    rw [update_eq_self] at h2
    refine h2.trans_eq ?_
    rw [hlow, update_self]
    norm_num
  -- the extended side
  have h2 : (3 / 8) ^ Y.card * ((3 / 8) ^ n / n.factorial * (1 / 16 * g₀)) ≤
      act (remain B g (t + mark (ring B g i)) {i}) (goal B g i) r 1 := by
    rw [remain_outer hB, act_mul, act_mul]
    have hp := (monoCone V).pow_mem (rad_mem_mono i) n W hWp hWm
    refine le_trans ?_ (act_near_ge hp.1 hp.2 Y r h1b fun _ _ => rfl)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    change _ ≤ act (rad i ^ n) W r R₀
    have h3 := rad_pow_ge hWp i (r := r) hR₀ (a := 1 / 2) (c := 1 / 16 * g₀) (by norm_num)
      (fun s hs hs' => ?_) n 1 (by norm_num) hR₁.ge
    · rw [show update R₀ i 1 = R₀ by rw [← hR₁, update_eq_self]] at h3
      refine le_trans (le_of_eq ?_) h3
      norm_num
    · have hsb : s ∈ Set.Icc (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs, hs'.trans hR₁.le⟩
      rw [hW, update_self, update_idem]
      have hs2 : s * (1 / 2) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg hsb.1 (by norm_num), by linarith only [hsb.1, hsb.2]⟩
      refine mul_le_mul ?_ ?_ (hG.1 r _ hlb) (pow_nonneg hsb.1 4)
      · exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hs 4)
      · refine hG.2 r _ hlb _ (update_box hR₀ i hs2) ?_
        rw [hlow]
        exact update_le_update_iff.mpr ⟨by linarith only [hs], fun _ _ => le_rfl⟩
  have h3 : 0 ≤ g₀ := hG.1 r _ hlb
  have h4 := mul_le_mul_of_nonneg_right (share_le l hd) h3
  calc _ ≤ share d * ((1 / 32) ^ l / l.factorial * g₀) :=
        mul_le_mul_of_nonneg_left h1 (share_pos d).le
    _ ≤ _ := by
        refine le_trans (le_of_eq ?_) (h4.trans (le_trans (le_of_eq ?_) h2))
        · ring
        · ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Diagonal
end
