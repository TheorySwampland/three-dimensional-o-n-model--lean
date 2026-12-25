module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Bridge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Face

/-! Lattice planes at all large scales for two half spaces with a gap, and the
sampled windows near them, summable/double.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth

open Radial (rad)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {n : Normal} {m : ℤ} {k M n₀ : ℕ} {f : Space → ℝ} {C : ℝ}

/-- The two half spaces at the level `m` with margin `2 ^ (k - M)`. -/
def Separates (n : Normal) (m : ℤ) (k M : ℕ) (U L : Site → Prop) : Prop :=
  ((∀ x, U x → m + 2^(k-M) ≤ n.ht x) ∧ ∀ x, L x → n.ht x ≤ m - 2^(k-M)) ∨
    ((∀ x, U x → n.ht x ≤ m - 2^(k-M)) ∧ ∀ x, L x → m + 2^(k-M) ≤ n.ht x)

theorem exists_plane {v : Fin 3 → ℤ} (hv : IsNormal v) {a b : ℝ} (hab : a < b) (n₀ : ℕ) :
    ∃ n : Normal, IsFace n ∧ ∃ M : ℕ, n₀ ≤ M ∧ ∀ k : ℕ, M ≤ k → ∃ m : ℤ,
      3 * 2^(k+n₀) + |m| ≤ 2^(k+M) ∧ Separates n m k M (fun x => b ≤ height v (dyadic k x))
        fun x => height v (dyadic k x) ≤ a := by
  obtain ⟨n,hn,s,c,hs,hc,hc',he⟩ := exists_face hv
  have hd : 0 < b - a := sub_pos.mpr hab
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (3 * 2^n₀ + |a| + |b| + 1 + 4/(b-a))
    (one_lt_two (α := ℝ))
  have h4 : 0 < 4/(b-a) := by positivity
  have ha := abs_nonneg a
  have hb := abs_nonneg b
  have hM1 : 4/(b-a) ≤ 2^M := by nlinarith [pow_pos (two_pos (α := ℝ)) n₀]
  have hM2 : 3 * 2^n₀ + |a| + |b| + 1 ≤ (2:ℝ)^M := by linarith
  refine ⟨n,hn,M,?_,fun k hk => ?_⟩
  · refine (Nat.pow_le_pow_iff_right one_lt_two).mp ?_
    have : (2:ℝ)^n₀ ≤ 2^M := by nlinarith [pow_pos (two_pos (α := ℝ)) n₀]
    exact_mod_cast this
  let R : ℝ := 2^k
  let r : ℝ := 2^(k-M)
  have hR : 0 < R := by positivity
  have hr1 : 1 ≤ r := one_le_pow₀ one_le_two
  have hr : r * 2^M = R := by simp only [r,R]; rw [← pow_add]; congr 1; omega
  have hgap : 4 * r ≤ R * (b-a) := by
    rw [div_le_iff₀ hd] at hM1
    nlinarith
  have hc1 : (1:ℝ) ≤ c := by exact_mod_cast hc
  have hc2 : (c:ℝ) ≤ 2 := by exact_mod_cast hc'
  let q : ℤ := ⌊(c:ℝ) * R * ((a+b)/2)⌋
  have q1 : (q:ℝ) ≤ c * R * ((a+b)/2) := Int.floor_le _
  have q2 : c * R * ((a+b)/2) < q + 1 := Int.lt_floor_add_one _
  have hcR : R ≤ c * R := le_mul_of_one_le_left hR.le hc1
  have hcg : R * (b-a) ≤ c * R * (b-a) := mul_le_mul_of_nonneg_right hcR hd.le
  have hH (x : Site) : ((s * n.ht x : ℤ) : ℝ) = c * R * height v (dyadic k x) := by
    rw [he x]
    simp only [height,dyadic_apply,R,Fin.sum_univ_three]
    push_cast
    field_simp
  have up (x : Site) (hx : b ≤ height v (dyadic k x)) : q + 2^(k-M) ≤ s * n.ht x := by
    have h1 : ((q + 2^(k-M) : ℤ) : ℝ) ≤ ((s * n.ht x : ℤ) : ℝ) := by
      rw [hH]
      push_cast
      have := mul_le_mul_of_nonneg_left hx (hR.le.trans hcR)
      change (q:ℝ) + r ≤ _
      linarith
    exact_mod_cast h1
  have low (x : Site) (hx : height v (dyadic k x) ≤ a) : s * n.ht x ≤ q - 2^(k-M) := by
    have h1 : ((s * n.ht x : ℤ) : ℝ) ≤ ((q - 2^(k-M) : ℤ) : ℝ) := by
      rw [hH]
      push_cast
      have := mul_le_mul_of_nonneg_left hx (hR.le.trans hcR)
      change _ ≤ (q:ℝ) - r
      linarith
    exact_mod_cast h1
  have hq : |(q:ℝ)| ≤ R * (|a| + |b| + 1) := by
    have hR1 : 1 ≤ R := one_le_pow₀ one_le_two
    have h1 : |c * R * ((a+b)/2)| ≤ R * (|a| + |b|) := by
      rw [abs_mul,abs_of_nonneg (hR.le.trans hcR),abs_div,abs_two]
      have := abs_add_le a b
      have h2 : (c:ℝ) * R ≤ 2 * R := mul_le_mul_of_nonneg_right hc2 hR.le
      calc _ ≤ 2 * R * ((|a| + |b|)/2) := mul_le_mul h2 (by linarith) (by positivity) (by positivity)
        _ = _ := by ring
    have h2 := abs_le.mp h1
    rw [abs_le]
    constructor <;> nlinarith
  have size (m : ℤ) (hm : |m| = |q|) : 3 * 2^(k+n₀) + |m| ≤ 2^(k+M) := by
    rw [hm]
    have : ((3 * 2^(k+n₀) + |q| : ℤ) : ℝ) ≤ ((2^(k+M) : ℤ) : ℝ) := by
      push_cast
      rw [pow_add,pow_add]
      have := mul_le_mul_of_nonneg_left hM2 hR.le
      change 3 * (R * 2^n₀) + |(q:ℝ)| ≤ R * 2^M
      linarith
    exact_mod_cast this
  rcases hs with rfl | rfl
  · refine ⟨q,size q rfl,.inl ⟨fun x hx => ?_,fun x hx => ?_⟩⟩
    · simpa using up x hx
    · simpa using low x hx
  · refine ⟨-q,size _ (abs_neg q),.inr ⟨fun x hx => ?_,fun x hx => ?_⟩⟩
    · have := up x hx
      linarith
    · have := low x hx
      linarith

theorem cube_mono {r s : ℕ} (h : r ≤ s) (x : Site) : cube r x ≤ cube s x := by
  rw [cube_apply,cube_apply]
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (Radial.mem_box_iff.mpr ((Radial.mem_box_iff.mp h1).trans h)) h2
  · exact zero_le_one
  · exact le_rfl

theorem abs_sample_le (hk : n₀ ≤ k) (hf : ∀ x, |f x| ≤ C * unitCube n₀ x) (x : Site) :
    |sample k f x| ≤ C * cube (2^(k+n₀)) x := by
  rw [← sample_unitCube hk,sample_apply,sample_apply]
  split_ifs
  · exact hf _
  · simp

/-- A sampled window and its mirror image stay in a larger box. -/
theorem inside_sample (hC : 0 ≤ C) (hk : n₀ ≤ k) (hM : n₀ ≤ M)
    (hm : 3 * 2^(k+n₀) + |m| ≤ 2^(k+M)) (hf : ∀ x, |f x| ≤ C * unitCube n₀ x) :
    Inside n m k M C (sample k f) := by
  have h1 := abs_sample_le hk hf
  refine ⟨fun x => (h1 x).trans (mul_le_mul_of_nonneg_left (cube_mono (Nat.pow_le_pow_right
    two_pos (by omega)) x) hC),fun x => ?_⟩
  rw [reflect_apply]
  refine (h1 _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [cube_apply,cube_apply]
  split_ifs with h2 h3
  · exact le_rfl
  · refine absurd (Radial.mem_box_iff.mpr ?_) h3
    have h4 := rad_mirror_le n m (n.mirror m x)
    rw [n.mirror_involutive m x] at h4
    have h5 : (rad (n.mirror m x) : ℤ) ≤ 2^(k+n₀) := by exact_mod_cast Radial.mem_box_iff.mp h2
    have h6 : (rad x : ℤ) ≤ ((2^(k+M) : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast h6
  · exact zero_le_one
  · exact le_rfl

theorem sample_support {x : Site} (hx : x ∈ (sample k f).support) : f (dyadic k x) ≠ 0 := by
  rw [Finsupp.mem_support_iff,sample_apply] at hx
  split_ifs at hx with h
  · exact hx
  · exact absurd rfl hx

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth
end
