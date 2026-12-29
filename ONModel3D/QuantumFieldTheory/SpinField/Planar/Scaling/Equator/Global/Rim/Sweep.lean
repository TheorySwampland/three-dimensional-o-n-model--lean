module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Rim.Sweep.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two wall moves and one bottom move

Use the same mesh for slope and depth after rescaling depth by
the horizontal distance to the wall. This makes each shifted depth
an exact lattice coordinate with no rounding loss. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Average

open Set (Icc Ioc)
open Finset (range mem_range)

variable {r q B D A d u : ℝ}

private theorem rectangle {δ : ℝ} {n : ℕ}
    (hr : 0 < r) (hu : u ∈ Icc (r/2) r) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (hp : 0 < δ) (hδ : δ ≤ d/256) (hn : 0 < n) (hs : (n:ℝ)*δ ≤ d/128)
    (ht : ∀ i < n, δ*i ≤ d/256)
    (f f' g : ℝ → ℝ → ℝ)
    (hf : ∀ H ∈ Icc (r/3) r, MonotoneOn (fun t => f t H) (Icc (-(1/128:ℝ)) (1/128)))
    (hf' : ∀ H ∈ Icc (r/3) r, MonotoneOn (fun t => f' t H) (Icc (-(1/128:ℝ)) (1/128)))
    (hg : ∀ t ∈ Icc (-d/256) (d/256), MonotoneOn (g t) (Icc (r/3) r))
    (bf : ∀ H ∈ Icc (r/3) r, f (1/128) H - f (-(1/128)) H ≤ B)
    (bf' : ∀ H ∈ Icc (r/3) r, f' (1/128) H - f' (-(1/128)) H ≤ B)
    (bg : ∀ t ∈ Icc (-d/256) (d/256), g t r - g t (r/3) ≤ B)
    (h : ∀ t ∈ Icc (-d/256) (d/256), ∀ H ∈ Icc (r/2) (3*r/4),
      D ≤ A + (f (t+δ) (H-t*u) - f (t-δ) (H-t*u)) +
        (f' (-t+δ) (H+t*u) - f' (-t-δ) (H+t*u)) +
        (g t (H+δ*u) - g t (H-δ*u))) :
    (n:ℝ)*(D-A) ≤ 10*B := by
  let Z (j : ℕ) := r/2 + δ*j*u
  let F (i j : ℕ) := f (δ*i+δ) (Z j) - f (δ*i-δ) (Z j)
  let G (i j : ℕ) := f' (-(δ*i)+δ) (Z (n+j)) - f' (-(δ*i)-δ) (Z (n+j))
  let W (i j : ℕ) := g (δ*i) (Z (n+j)+δ*u) - g (δ*i) (Z (n+j)-δ*u)
  have hu₀ : 0 < u := (half_pos hr).trans_le hu.1
  have hd' := hd.2
  have he (i : ℕ) (hi : i ≤ n) : δ*i ≤ 1/256 := by
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hp.le
    linarith only [hh,hs,hd']
  have hz (j : ℕ) (hj : j ≤ n+n+n) : Z j ∈ Icc (r/2) (3*r/4) := by
    have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hj) hp.le
    simp only [Nat.cast_add] at h₁
    have h₂ : δ*j ≤ 3/256 := by linarith only [h₁,hs,hd']
    refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right h₂ hu₀.le,hu.2,hr]
  have hz' (j : ℕ) (h : j < n+n+n) : Z j ∈ Icc (r/3) r :=
    ⟨(show r/3 ≤ r/2 by linarith).trans (hz j h.le).1,
      (hz j h.le).2.trans (by linarith)⟩
  have hj (j : ℕ) (h : j < n+n) : Z j ∈ Icc (r/3) r := hz' j (by omega)
  have hj' (j : ℕ) (h : j < n+n) : Z (n+j) ∈ Icc (r/3) r := hz' (n+j) (by omega)
  have hx (i : ℕ) (hi : i ≤ n+1) : δ*i ∈ Icc (-(1/128:ℝ)+δ) (1/128+δ) := by
    have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hi) hp.le
    rw [Nat.cast_add,Nat.cast_one] at h₁
    exact ⟨by linarith only [hδ,hd',show 0 ≤ δ*i by positivity],
      by linarith only [h₁,he n le_rfl]⟩
  have hi (i : ℕ) (h : i < n) : δ*i ∈ Icc (-d/256) (d/256) :=
    ⟨by linarith only [hd.1,show 0 ≤ δ*i by positivity],ht i h⟩
  have hδ' : δ ≤ 1/256 := by linarith only [hδ,hd']
  refine grid (B := B) hn F G W ?_ ?_ ?_ ?_ ?_ ?_
  · intro i h₁ j h₂
    apply sub_nonneg.mpr
    exact hf _ (hj j h₂) ⟨by linarith [(hx i (by omega)).1],by linarith [he i h₁.le]⟩
      ⟨by linarith [show 0 ≤ δ*i by positivity],by linarith [he i h₁.le]⟩ (by linarith)
  · intro i h₁ j h₂
    apply sub_nonneg.mpr
    have h₃ : 0 ≤ δ*i := by positivity
    exact hf' _ (hj' j h₂) ⟨by linarith [he i h₁.le],by linarith⟩
      ⟨by linarith [he i h₁.le],by linarith [hδ,hd']⟩ (by linarith)
  · intro j h₂
    exact increment (hf _ (hj j h₂)) (bf _ (hj j h₂)) hx
  · intro j h₂
    refine decreasing (hf' _ (hj' j h₂)) (bf' _ (hj' j h₂)) ?_
    simpa only [neg_neg] using hx
  · intro i h₁
    have he' (j : ℕ) (hj' : j ≤ n+1) :
        δ*u*j ∈ Icc (r/3+δ*u-Z n) (r+δ*u-Z n) := by
      have h₁' := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hj')
        (mul_pos hp hu₀).le
      rw [Nat.cast_add,Nat.cast_one] at h₁'
      unfold Z
      constructor
      · have hh := mul_le_mul_of_nonneg_right (show δ ≤ 1/256 by linarith) hu₀.le
        linarith only [show 0 ≤ δ*u*j by positivity,show 0 ≤ δ*n*u by positivity,hh,hu.2,hr]
      have hh := mul_le_mul_of_nonneg_right (he n le_rfl) hu₀.le
      linarith only [h₁',hh,hu.2,hr]
    have hu' := increment (f := fun x => g (δ*i) (Z n+x)) (u := r/3-Z n) (v := r-Z n)
      (fun _ hx _ hy hxy => hg _ (hi i h₁)
        ⟨by linarith [hx.1],by linarith [hx.2]⟩
        ⟨by linarith [hy.1],by linarith [hy.2]⟩ (by linarith only [hxy]))
      (by simpa only [add_sub_cancel] using bg _ (hi i h₁))
      (n := n) (δ := δ*u) (fun j hj' => by
        obtain ⟨ha,hb⟩ := he' j hj'
        exact ⟨by linarith,by linarith⟩)
    refine le_trans ?_ hu'
    refine (Finset.sum_congr rfl fun j _ => ?_).le
    simp only [W,Z,Nat.cast_add]
    ring_nf
  intro i h₁ j h₂
  have ha : Z (n-i+j) = Z (n+j) - δ*i*u := by
    simp only [Z,Nat.cast_add,Nat.cast_sub h₁.le]
    ring
  have he' : Z (n+(i+j)) = Z (n+j) + δ*i*u := by
    simp only [Z,Nat.cast_add]
    ring
  dsimp only [F,G,W]
  rw [ha,he']
  exact h _ (hi i h₁) _ (hz (n+j) (by omega))

/-- A common bound for the two wall increments and the bottom increment. -/
theorem le
    (hr : 0 < r) (hu : u ∈ Icc (r/2) r) (hd : d ∈ Ioc (0:ℝ) (1/2))
    (hq : 0 < q) (hδ : 16*q/d ≤ d/256) (hb : 0 ≤ B)
    (f f' g : ℝ → ℝ → ℝ)
    (hf : ∀ H ∈ Icc (r/3) r, MonotoneOn (fun t => f t H) (Icc (-(1/128:ℝ)) (1/128)))
    (hf' : ∀ H ∈ Icc (r/3) r, MonotoneOn (fun t => f' t H) (Icc (-(1/128:ℝ)) (1/128)))
    (hg : ∀ t ∈ Icc (-d/256) (d/256), MonotoneOn (g t) (Icc (r/3) r))
    (bf : ∀ H ∈ Icc (r/3) r, f (1/128) H - f (-(1/128)) H ≤ B)
    (bf' : ∀ H ∈ Icc (r/3) r, f' (1/128) H - f' (-(1/128)) H ≤ B)
    (bg : ∀ t ∈ Icc (-d/256) (d/256), g t r - g t (r/3) ≤ B)
    (h : ∀ t ∈ Icc (-d/256) (d/256), ∀ H ∈ Icc (r/2) (3*r/4),
      D ≤ A + (f (t+16*q/d) (H-t*u) - f (t-16*q/d) (H-t*u)) +
        (f' (-t+16*q/d) (H+t*u) - f' (-t-16*q/d) (H+t*u)) +
        (g t (H+16*q/d*u) - g t (H-16*q/d*u))) :
    D ≤ A + (40960/d^2)*q*B := by
  let δ := 16*q/d
  have hd₀ := hd.1
  have hp : 0 < δ := by unfold δ; positivity
  let n := ⌈d/256/δ⌉₊
  have hl : d/256 ≤ (n:ℝ)*δ := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have hc : (n:ℝ)*δ ≤ d/128 := by
    have hk : (n:ℝ) < d/256/δ+1 := Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ hp] at hk
    linarith only [hk,show δ ≤ d/256 from hδ]
  have ht (i : ℕ) (hi : i < n) : δ*i ≤ d/256 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hp).mp (Nat.lt_ceil.mp hi)).le
  have hm := rectangle hr hu hd hp hδ hn hc ht f f' g hf hf' hg bf bf' bg h
  have hz : 40960/d^2*q*B*(d/256) = δ*(10*B) := by
    unfold δ
    field_simp
    ring
  have ho : 0 ≤ 40960/d^2*q*B := by positivity
  apply sub_le_iff_le_add'.mp
  apply le_of_mul_le_mul_right _ (show 0 < (n:ℝ) * δ by positivity)
  calc
    _ = (n:ℝ)*(D-A)*δ := by ring
    _ ≤ δ*(10*B) := (mul_le_mul_of_nonneg_right hm hp.le).trans_eq (mul_comm ..)
    _ = _ := hz.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hl ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rim.Average
end
