module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Diameter

/-! Dyadic diameter classes. We use a grid eight times larger than the scale
passed to the merge estimate, and truncate before the latter falls below one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset Cumulant.Count

variable {ι : Type} {R k : ℕ} {x : ι → Site}

def width (R k : ℕ) : ℝ := (R:ℝ) / 2^k

theorem width_le (R k : ℕ) : width R k ≤ R :=
  div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))

theorem width_one (hR : 1 ≤ R) (hk : k ≤ Nat.log 2 R) : 1 ≤ width R k :=
  one_le_scale hR hk

theorem width_mul (R k : ℕ) : ((8*R:ℕ):ℝ)/2^k = 8 * width R k := by
  unfold width; push_cast; ring

structure Slice (R k : ℕ) (x : ι → Site) : Prop where
  index : k ≤ Nat.log 2 R
  near : Narrow (8 * width R k) x
  far : k < Nat.log 2 R → ∃ i j c, 8 * width R k < |(x i c:ℝ) - x j c|

theorem exists_slice (hx : Narrow (8*R) x) : ∃ k, Slice R k x := by
  classical
  let P (k : ℕ) := Narrow (8 * width R k) x
  have hp : P 0 := by simpa [P,width] using hx
  let k := Nat.findGreatest P (Nat.log 2 R)
  refine ⟨k,Nat.findGreatest_le _,Nat.findGreatest_spec (Nat.zero_le _) hp,fun h => ?_⟩
  have h₁ : ¬P (k+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h
  unfold P Narrow at h₁
  push Not at h₁
  obtain ⟨i,j,c,hc⟩ := h₁
  refine ⟨i,j,c,lt_of_eq_of_lt ?_ hc⟩
  unfold width
  rw [pow_succ]
  ring

theorem Slice.grid (h : Slice R k x) : k ≤ Nat.log 2 (8*R) :=
  h.index.trans (Nat.log_mono_right (by omega))

theorem Slice.neighbor (h : Slice R k x) (hR : 1 ≤ R) (a b : ι) :
    Cumulant.Count.cell (8*R) k (x a) ∈ around (8*R) k (x b) :=
  cell_around (by omega) h.grid (by rw [width_mul]; exact h.near a b)

theorem Slice.wide (h : Slice R k x) (hL : 2 ≤ width R k) :
    ∃ i j c, 8 * width R k < |(x i c:ℝ) - x j c| := by
  refine h.far (lt_of_le_of_ne h.index fun e => ?_)
  exact (last_scale R).not_ge (e ▸ hL)

variable [DecidableEq ι] {z : ι → Site} {D T U : Finset ι} {d : ι → ℕ}
  {f : (ι → Site) → ℝ}

theorem End.side (e : End D d z f x T U) (h : Slice R k (shifted x z U)) :
    ∀ i ∈ T, 100 * (d i:ℝ) < 16 * width R k := by
  intro i hi
  by_contra! he
  exact e.small i hi (fun a b c => (h.near a b c).trans (by linarith))

theorem End.discard (e : End D d z f x T U) (h : Slice R k (shifted x z U))
    (hd : ∀ i ∈ D, 1 ≤ d i) : ∀ i ∈ D \ T, width R k ≤ 16 * d i := by
  intro i hi
  have h₀ : 1 ≤ (d i:ℝ) := by exact_mod_cast hd i (mem_sdiff.mp hi).1
  rcases lt_or_ge (width R k) 2 with hs|hs
  · linarith
  obtain ⟨a,b,c,hc⟩ := h.wide hs
  linarith [e.large i hi a b c]

theorem End.across (e : End D d z f x T U) (h : Slice R k (shifted x z U))
    (hz : ∀ i ∈ D, ∀ c, |z i c| ≤ (d i:ℤ)) {M : ℝ} (hM : 2 ≤ M) :
    ∀ V ⊆ T, Across M (width R k) (shifted (shifted x z U) z V) := by
  intro V hv hm
  have hl := hM.trans hm
  obtain ⟨a,b,c,hc⟩ := h.wide hl
  have h₀ (i : ι) (hi : i ∈ V) (u : Fin 3) : |(z i u:ℝ)| ≤ width R k := by
    have h₁ : |(z i u:ℝ)| ≤ d i := by exact_mod_cast hz i (e.rest (hv hi)) u
    linarith [e.side h i (hv hi)]
  have h₁ := abs_le.mp (shift_dist (by linarith) h₀ (shifted x z U) a c)
  have h₂ := abs_le.mp (shift_dist (by linarith) h₀ (shifted x z U) b c)
  refine ⟨a,b,c,?_⟩
  by_contra! hv'
  have h₃ := abs_le.mp hv'
  exact hc.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
