module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Curvature
import Mathlib.Tactic.FieldSimp

/-! The wave of the interface is the corner wave of the transverse square,
and its curvature bounds the curvature of every time table on a prism with
even sides, center/frequency.md, lines 80–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem wave_eq {n M q s : ℕ} [NeZero n] [NeZero M] (hq : 0 < q) (hs : 2 * q * s = M)
    (hl : s < M) : wave n M q = timeTable (corner ((s : ℕ) : ZMod M)) := by
  have hM : (M : ℝ) = 2 * q * s := by exact_mod_cast hs.symm
  have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hs' : (s : ℝ) ≠ 0 := by
    refine Nat.cast_ne_zero.mpr fun h => ?_
    rw [h,mul_zero] at hs
    exact NeZero.ne M hs.symm
  have hc (x : ZMod M) : cosine ((s : ℕ) : ZMod M) x = Real.cos (Real.pi * x.val / q) := by
    rw [cosine_eq,ZMod.val_cast_of_lt hl,hM]
    congr 1
    field_simp
  funext e
  simp only [wave,timeTable,corner,hc]

theorem stiffness_bound {n M q : ℕ} [NeZero n] [NeZero M] (hβ : 0 ≤ β) (h : i ≠ j)
    (hn : 2 ∣ n) (hq : 2 ≤ q) (hM : 2 * q ∣ M)
    (hp : 0 ≤ torusCurvature β (prismMap n M) i j (wave n M q)) (α : Prism n M → ℝ) :
    torusCurvature β (prismMap n M) i j (timeTable α) ≤
      stiffness β i j n M q * ∑ x, α x^2 + β * (roughness q α / q) := by
  obtain ⟨s,rfl⟩ := hM
  obtain ⟨a,rfl⟩ := hn
  have ha : a ≠ 0 := fun h => NeZero.ne (2*a) (by rw [h,mul_zero])
  have hs0 : s ≠ 0 := fun h => NeZero.ne (2*q*s) (by rw [h,mul_zero])
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  have hqs : q * s ≠ 0 := Nat.mul_ne_zero (by omega) hs0
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hqs
  have hl : 2 * q * s = len m := by rw [mul_assoc,hm]; rfl
  have h2s : 2 * s ≤ m + 1 := (Nat.mul_le_mul_right s hq).trans_eq hm
  have hsl : s < 2 * q * s := by
    rw [mul_assoc,hm]
    omega
  have hw := wave_eq (n := 2 * r.succ) (by omega : 0 < q) rfl hsl
  rw [hw] at hp
  rw [stiffness,hw]
  generalize hMM : 2 * q * s = M at *
  subst hl
  have hv : ((s : ℕ) : ZMod (len m)).val = s := ZMod.val_cast_of_lt hsl
  have hk : height ((s : ℕ) : ZMod (len m)) = s := by
    rw [height,hv]
    unfold len
    omega
  have hκ : 2 * ((s : ℕ) : ZMod (len m)) ≠ 0 := by
    have h1 : 2 * ((s : ℕ) : ZMod (len m)) = ((2*s : ℕ) : ZMod (len m)) := by push_cast; rfl
    rw [h1]
    intro h0
    have h2 := (ZMod.natCast_eq_zero_iff _ _).mp h0
    have h3 := Nat.le_of_dvd (by omega) h2
    unfold len at h3
    omega
  have hc := curvature_le (r := r) hβ h (by omega : 0 < q) hMM hk (by omega) hκ hp α
  have hcast : ((len r * (len m)^2 : ℕ) : ℝ) = ((2 * r.succ : ℕ) : ℝ) * (len m : ℝ)^2 := by
    push_cast [len]
    ring
  rw [hcast] at hc
  exact hc

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
