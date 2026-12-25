module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Flux.Layer

/-! First differences of a kernel with an inverse cube for its second
differences, by comparison of a long and a short step, reconnect/prefix.md
after (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step)
open Radial (rad)

variable {κ : Site → ℝ} {A B : ℝ} {d : ℕ}

theorem Far.add {κ' : Site → ℝ} (h : Far κ A d) (h' : Far κ' B d) :
    Far (fun x => κ x + κ' x) (A+B) d where
  nonneg := add_nonneg h.nonneg h'.nonneg
  scale := h.scale
  even x := by rw [h.even,h'.even]
  value x hx := by
    rw [add_div]
    exact (abs_add_le _ _).trans (add_le_add (h.value x hx) (h'.value x hx))
  curve x k hx := by
    rw [add_div,show κ (x + step k) + κ' (x + step k) - 2 * (κ x + κ' x) +
      (κ (x - step k) + κ' (x - step k)) = (κ (x + step k) - 2 * κ x + κ (x - step k)) +
        (κ' (x + step k) - 2 * κ' x + κ' (x - step k)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (h.curve x k hx) (h'.curve x k hx))

theorem Far.slope_far (h : Far κ A d) {x : Site} (k : Fin 3) (hx : 64*d ≤ rad x) :
    |κ (x + step k) - κ x| ≤ 34 * A / (rad x : ℝ)^2 := by
  have hA := h.nonneg
  have hd := h.scale
  set t := rad x
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  let g (s : ℕ) : ℝ := κ (x + s • step k)
  have hrad (s : ℕ) (hs : 2*s ≤ t) : (t:ℝ)/2 ≤ rad (x + s • step k) ∧ 32*d ≤ rad (x + s • step k) := by
    have h1 : t ≤ rad (x + s • step k) + s := by
      have h2 := Radial.rad_add_le (x + s • step k) (-(s • step k))
      rw [add_neg_cancel_right,Radial.rad_neg] at h2
      have h3 : rad (s • step k) ≤ s := by
        refine Finset.sup_le fun l _ => ?_
        by_cases hl : l = k
        · subst hl; simp [step]
        · simp [step,hl]
      omega
    constructor
    · rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : t ≤ rad (x + s • step k) * 2)
    · omega
  have hcurve (s : ℕ) (hs : 2*(s+1) ≤ t) : |g (s+2) - 2 * g (s+1) + g s| ≤ 8 * A / (t:ℝ)^3 := by
    have h1 := hrad (s+1) hs
    have h2 := h.curve (x + (s+1) • step k) k (by omega)
    have e1 : x + (s+1) • step k + step k = x + (s+2) • step k := by
      rw [succ_nsmul _ (s+1),add_assoc]
    have e2 : x + (s+1) • step k - step k = x + s • step k := by
      rw [succ_nsmul]
      abel
    rw [e1,e2] at h2
    refine h2.trans ?_
    have h3 : 8 * A / (t:ℝ)^3 = A / ((t:ℝ)/2)^3 := by field_simp; ring
    rw [h3]
    have := h1.1
    gcongr
  have hdrift (s : ℕ) (hs : 2*s ≤ t) : |(g (s+1) - g s) - (g 1 - g 0)| ≤ s * (8 * A / (t:ℝ)^3) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have h1 := hcurve s hs
      have h2 := ih (by omega)
      have h3 := abs_add_le (g (s+2) - 2 * g (s+1) + g s) ((g (s+1) - g s) - (g 1 - g 0))
      rw [show g (s+2) - 2 * g (s+1) + g s + ((g (s+1) - g s) - (g 1 - g 0)) =
        (g (s+1+1) - g (s+1)) - (g 1 - g 0) by ring] at h3
      push_cast
      linarith
  have hlong (n : ℕ) (hn : 2*n ≤ t) :
      |(g n - g 0) - n * (g 1 - g 0)| ≤ (n:ℝ)^2 * (8 * A / (t:ℝ)^3) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hdrift n (by omega)
      have h2 := ih (by omega)
      have h3 := abs_add_le ((g n - g 0) - n * (g 1 - g 0)) ((g (n+1) - g n) - (g 1 - g 0))
      rw [show (g n - g 0) - n * (g 1 - g 0) + ((g (n+1) - g n) - (g 1 - g 0)) =
        (g (n+1) - g 0) - ((n+1 : ℕ):ℝ) * (g 1 - g 0) by push_cast; ring] at h3
      have h4 : 0 ≤ 8 * A / (t:ℝ)^3 := by positivity
      push_cast at h3 ⊢
      nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  set n := t/4
  have hn0 : (t:ℝ)/8 ≤ n := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : t ≤ n*8)
  have hn1 : (n:ℝ) ≤ t/4 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (by omega : n*4 ≤ t)
  have hnp : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hn0
  have hval (s : ℕ) (hs : 2*s ≤ t) : |g s| ≤ 2 * A / t := by
    have h1 := hrad s hs
    refine (h.value _ (by omega)).trans ?_
    have h3 : 2 * A / (t:ℝ) = A / ((t:ℝ)/2) := by field_simp
    rw [h3]
    have := h1.1
    gcongr
  have h5 := hlong n (by omega)
  have h6 : (n:ℝ) * |g 1 - g 0| ≤ 4 * A / t + (n:ℝ)^2 * (8 * A / (t:ℝ)^3) := by
    rw [← abs_of_pos hnp,← abs_mul,abs_of_pos hnp]
    have h7 := abs_sub_abs_le_abs_sub ((n:ℝ) * (g 1 - g 0)) (g n - g 0)
    rw [abs_sub_comm ((n:ℝ) * (g 1 - g 0)) (g n - g 0)] at h7
    have h8 := (abs_sub (g n) (g 0)).trans (add_le_add (hval n (by omega)) (hval 0 (by omega)))
    have h9 : 2 * A / (t:ℝ) + 2 * A / t = 4 * A / t := by ring
    linarith
  have h7 : |g 1 - g 0| ≤ 34 * A / (t:ℝ)^2 := by
    refine le_of_mul_le_mul_left (h6.trans ?_) hnp
    have e1 : 4 * A / (t:ℝ) = ((t:ℝ)/8) * (32 * A / (t:ℝ)^2) := by field_simp; ring
    have e2 : (n:ℝ)^2 * (8 * A / (t:ℝ)^3) ≤ (n:ℝ) * (2 * A / (t:ℝ)^2) := by
      have e3 : (2 * A / (t:ℝ)^2) = ((t:ℝ)/4) * (8 * A / (t:ℝ)^3) := by field_simp; ring
      rw [e3,sq,mul_assoc]
      gcongr
    have e4 : ((t:ℝ)/8) * (32 * A / (t:ℝ)^2) ≤ (n:ℝ) * (32 * A / (t:ℝ)^2) := by gcongr
    have e5 : (n:ℝ) * (34 * A / (t:ℝ)^2) =
        (n:ℝ) * (32 * A / (t:ℝ)^2) + (n:ℝ) * (2 * A / (t:ℝ)^2) := by ring
    linarith
  simpa [g] using h7

/-- One finite constant for all first differences. -/
theorem Far.slope (h : Far κ A d) : ∃ b, A ≤ b ∧ ∀ x k, 0 < rad x →
    |κ (x + step k) - κ x| ≤ b / (rad x : ℝ)^2 := by
  have h0 := h.nonneg
  let f (x : Site) : ℝ := ∑ k, |κ (x + step k) - κ x| * (rad x : ℝ)^2
  have hf (x : Site) : 0 ≤ f x := Finset.sum_nonneg fun k _ => by positivity
  have hS : 0 ≤ ∑ x ∈ box (64*d), f x := Finset.sum_nonneg fun x _ => hf x
  refine ⟨34*A + ∑ x ∈ box (64*d), f x,by linarith,fun x k hx => ?_⟩
  have hx0 : (0:ℝ) < rad x := by exact_mod_cast hx
  rcases le_or_gt (64*d) (rad x) with hl | hl
  · refine (h.slope_far k hl).trans ?_
    gcongr
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have h1 : |κ (x + step k) - κ x| * (rad x : ℝ)^2 ≤ f x :=
      Finset.single_le_sum (f := fun k => |κ (x + step k) - κ x| * (rad x : ℝ)^2)
        (fun k _ => by positivity) (Finset.mem_univ k)
    have h2 : f x ≤ ∑ x ∈ box (64*d), f x :=
      Finset.single_le_sum (fun x _ => hf x) (Radial.mem_box_iff.mpr hl.le)
    linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
