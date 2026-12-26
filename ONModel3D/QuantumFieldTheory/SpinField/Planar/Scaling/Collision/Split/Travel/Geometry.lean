module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel.Definition
public import MaximalCorrelation.Basis

/-! A path translating one group of sites. Every step of the path
separates the two centers in its own normal direction. All labels on
either side stay in the same half-space with a margin of several layers. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel

open QFTInfra.LatticeMaximalCorrelation (Normal exists_good_path)

variable {k b : ℕ} {x y w : Site} {u v : Fin k → Site} {E : ℝ}
    {F : (Fin k → Site) → (Fin k → Site) → ℝ}

private theorem height (n : Normal) (hx : dist x y ≤ 7 * (b:ℝ)) :
    |n.ht x - n.ht y| ≤ 14 * (b:ℤ) := by
  have h : |(n.ht x : ℝ) - n.ht y| ≤ 14 * (b:ℝ) := by
    linarith only [hx,n.ht_bound x y]
  exact_mod_cast h

private theorem separate (n : Normal) (h : 32 * (b:ℤ) ≤ n.ht y - n.ht x)
    (hu : ∀ i, dist (u i) x ≤ 7 * (b:ℝ)) (hv : ∀ i, dist (v i) y ≤ 7 * (b:ℝ)) :
    ∃ d : ℤ, (∀ i, n.ht (u i) ≤ d - 3 * (b:ℤ)) ∧ (∀ i, d + (b:ℤ) ≤ n.ht (v i)) := by
  refine ⟨n.ht x + 17 * (b:ℤ), fun i => ?_, fun i => ?_⟩
  · have := (abs_le.mp (height n (hu i))).2
    omega
  · have := (abs_le.mp (height n (hv i))).1
    omega

/-- The sign of the height difference decides which of the two groups
is lower. Stationarity and exchange allow the same one-step estimate
to be used in either case. -/
theorem along_path (hE : 0 ≤ E)
    (hswap : ∀ (p : Site) u v, F (fun i => p + v i) (fun i => p + u i) = F u v)
    (hstep : ∀ (n : Normal) (d : ℤ) (u v : Fin k → Site),
      (∀ i, n.ht (u i) ≤ d - 3 * (b:ℤ)) → (∀ i, d + (b:ℤ) ≤ n.ht (v i)) →
      |F (fun i => u i - n.v) v - F u v| ≤ E)
    (hg : 32 * (b:ℝ) ≤ dist x y)
    (hu : ∀ i, dist (u i) x ≤ 2 * (b:ℝ)) (hv : ∀ i, dist (v i) y ≤ 2 * (b:ℝ))
    (hw : ‖w‖ ≤ (b:ℝ)) :
    |F (fun i => w + u i) v - F u v| ≤ 5 * ‖w‖ * E := by
  obtain ⟨p,m,h₀,hw',hl,he,hd⟩ := exists_good_path (x-y) w
  rw [dist_zero_right] at hl
  let U (a : ℕ) (i : Fin k) := p a + u i
  have hU (a : ℕ) (ha : a ≤ m) (i : Fin k) : dist (U a i) x ≤ 7 * (b:ℝ) := by
    have h := hd a ha
    simp only [dist_zero_right] at h
    have h' := dist_add_add_le (p a) (u i) 0 x
    rw [zero_add,dist_zero_right] at h'
    exact h'.trans (by linarith only [hu i,h,hw])
  have hV (i : Fin k) : dist (v i) y ≤ 7 * (b:ℝ) := by
    linarith only [hv i, Nat.cast_nonneg (α := ℝ) b]
  let f (a : ℕ) := F (U a) v
  have edge (a c : ℕ) (ha : a ≤ m) (hc : c ≤ m) (n : Normal)
      (hn : dist (x-y) 0 ≤ |(n.ht (x-y) : ℝ)|) (hp : p c = p a + n.v) :
      |f c - f a| ≤ E := by
    rw [dist_zero_right, ← dist_eq_norm,map_sub] at hn
    have hn' : 32 * (b:ℤ) ≤ |n.ht x - n.ht y| := by exact_mod_cast hg.trans hn
    have hshift : (fun i => U c i - n.v) = U a := by
      funext i
      simp [U,hp,add_right_comm (p a) n.v]
    rcases le_abs.mp hn' with h|h
    · obtain ⟨d,hl,hr⟩ := separate n h hV (hU a ha)
      have hs := hstep n d v (U a) hl hr
      have h₁ : F (fun i => v i - n.v) (U a) = f c := by
        have h' := hswap (-n.v) (U c) v
        rw [show (fun i => -n.v + U c i) = U a by
          simpa only [sub_eq_neg_add] using hshift] at h'
        simpa only [sub_eq_neg_add,f] using h'
      have h₂ : F v (U a) = f a := by simpa only [zero_add,f] using hswap 0 (U a) v
      rwa [h₁,h₂] at hs
    · obtain ⟨d,hl,hr⟩ := separate n (by omega : 32 * (b:ℤ) ≤ n.ht y - n.ht x)
        (hU c hc) hV
      have hs := hstep n d (U c) v hl hr
      rw [hshift,abs_sub_comm] at hs
      exact hs
  have hdif (a : ℕ) (ha : a < m) : |f (a+1) - f a| ≤ E := by
    obtain ⟨n,hn,h|h⟩ := he a ha
    · exact edge a (a+1) ha.le ha n hn h
    · rw [abs_sub_comm]
      exact edge (a+1) a ha ha.le n hn (by rw [h,sub_add_cancel])
  have h := Finset.abs_sum_le_sum_abs (fun i => f (i+1) - f i) (Finset.range m)
  rw [Finset.sum_range_sub] at h
  have hs := h.trans (Finset.sum_le_card_nsmul _ _ _ fun i hi => hdif i (Finset.mem_range.mp hi))
  rw [Finset.card_range,nsmul_eq_mul] at hs
  simpa only [f,U,h₀,hw',zero_add] using hs.trans (mul_le_mul_of_nonneg_right hl hE)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Travel
