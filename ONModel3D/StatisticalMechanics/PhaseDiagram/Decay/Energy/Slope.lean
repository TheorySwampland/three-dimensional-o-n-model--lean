module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Motion

/-! First differences in every coordinate direction and the Laplacian on an
axis, summable/laplacian.md (3). A transverse step is a diagonal step followed
by a step against the largest coordinate, and the transverse second difference
is the diagonal one minus the axial one. No lattice spectral cone is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open Infrared (step)
open Radial (rad lap)

variable {F : Site → ℝ} {w : ℕ → ℝ}

theorem diff_one (a : ℕ → ℝ) : diff 1 a 0 = a 0 - a 1 := rfl

theorem diff_two (a : ℕ → ℝ) : diff 2 a 0 = a 0 - 2 * a 1 + a 2 := by
  change a 0 - a 1 - (a 1 - a 2) = _
  ring

theorem Gain.axis_one (h : Gain F w) {z : Site} {s d : ℕ} (hs : 2 ≤ s)
    (hz : ((s+d : ℕ) : ℤ) ≤ z 0) : ((d:ℝ)+1) * |F (z + step 0) - F z| ≤ w s := by
  have h0 := h.axis z s d 1 hs (by simpa using hz)
  have he : z + 1 • Side.axis.normal = z + step 0 := by
    ext k; fin_cases k <;> simp [Side.normal,step]
  rwa [diff_one,he,zero_smul,add_zero,pow_one,abs_sub_comm] at h0

theorem Gain.diagonal_one (h : Gain F w) {z : Site} {s d : ℕ} (hs : 2 ≤ s)
    (hz : 2 * ((s+d : ℕ) : ℤ) ≤ z 0 + z 1) :
    ((d:ℝ)+1) * |F (z + step 0 + step 1) - F z| ≤ w s := by
  have h0 := h.diagonal z s d 1 hs (by simpa using hz)
  have he : z + 1 • Side.diagonal.normal = z + step 0 + step 1 := by
    ext k; fin_cases k <;> simp [Side.normal,step]
  rwa [diff_one,he,zero_smul,add_zero,pow_one,abs_sub_comm] at h0

private theorem slope_core (h : Gain F w) {z u : Site} {t : ℕ} (ht : 8 ≤ t) (h0 : z 0 = t)
    (h1 : 0 ≤ z 1) (hu : (u = step 0 ∨ u = -step 0) ∨ u = step 1 ∨ u = -step 1) :
    ((t/8 : ℕ) + 1 : ℝ) * |F (z + u) - F z| ≤ 2 * w (t/4) := by
  have hs : 2 ≤ t/4 := by omega
  have hd : (0:ℝ) ≤ (t/8 : ℕ) + 1 := by positivity
  have ha := h.axis_one (z := z) (s := t/4) (d := t/8) hs (by omega)
  have hb := h.axis_one (z := z - step 0) (s := t/4) (d := t/8) hs
    (by simp only [Pi.sub_apply,step,Pi.single_eq_same]; omega)
  rw [sub_add_cancel] at hb
  have hw : 0 ≤ w (t/4) := (mul_nonneg hd (abs_nonneg _)).trans ha
  have hc (p q r : ℝ) (h1 : ((t/8 : ℕ) + 1 : ℝ) * |p - q| ≤ w (t/4))
      (h2 : ((t/8 : ℕ) + 1 : ℝ) * |r - q| ≤ w (t/4)) :
      ((t/8 : ℕ) + 1 : ℝ) * |p - r| ≤ 2 * w (t/4) := by
    have h3 := mul_le_mul_of_nonneg_left (abs_sub_le p q r) hd
    rw [abs_sub_comm q r,mul_add] at h3
    linarith
  rcases hu with (rfl | rfl) | rfl | rfl
  · linarith
  · rw [← sub_eq_add_neg,abs_sub_comm]
    linarith
  · have hg := h.diagonal_one (z := z - step 0) (s := t/4) (d := t/8) hs (by
      simp [step]; omega)
    rw [sub_add_cancel] at hg
    exact hc _ _ _ hg hb
  · have hg := h.diagonal_one (z := z + -step 1) (s := t/4) (d := t/8) hs (by
      simp [step]; omega)
    rw [show z + -step 1 + step 0 + step 1 = z + step 0 by abel] at hg
    rw [abs_sub_comm] at hg ha
    exact hc _ _ _ hg ha

/-- The first lattice difference gains the inverse radius. -/
theorem Gain.slope (h : Gain F w) (hc : Cubic F) (x : Site) (k : Fin 3) (hx : 8 ≤ rad x) :
    |F (x + step k) - F x| ≤ 16 / rad x * w (rad x / 4) := by
  obtain ⟨e,ε,hε,h0,h1,hu⟩ := exists_motion x k
  have h2 := slope_core h hx h0 h1 hu
  rw [← motion_add,hc.motion e hε,hc.motion e hε] at h2
  have hr : (0:ℝ) < rad x := by exact_mod_cast (by omega : 0 < rad x)
  have hd : (rad x : ℝ) / 8 ≤ (rad x / 8 : ℕ) + 1 := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (by omega : rad x ≤ (rad x / 8 + 1) * 8)
  have h3 := (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans h2
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  linarith

theorem axis_eq (t : ℕ) : axis t = t • step 0 := by
  ext k; fin_cases k <;> simp [axis,step]

/-- The Laplacian on an axis gains the square of the inverse distance. -/
theorem Gain.laplace (h : Gain F w) (hc : Cubic F) {t : ℕ} (ht : 8 ≤ t) :
    |lap F (Decay.axis t)| ≤ 1280 / (t:ℝ)^2 * w (t/4) := by
  set d := t/16
  have hs : 2 ≤ t/4 := by omega
  have hd : (0:ℝ) < ((d:ℝ)+1)^2 := by positivity
  have ha := h.axis ![(t:ℤ)-1,0,0] (t/4) d 2 hs (by simp [d]; omega)
  have hb := h.axis ![(t:ℤ)-1,-1,0] (t/4) d 2 hs (by simp [d]; omega)
  have hg := h.diagonal ![(t:ℤ)-1,-1,0] (t/4) d 2 hs (by simp [d]; omega)
  rw [diff_two] at ha hb hg
  have hf (x y : Site) (e : Equiv.Perm (Fin 3)) (ε : Fin 3 → ℤ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
      (he : motion e ε x = y) : F y = F x := by rw [← he,hc.motion e hε]
  have hp (a b : ℤ) (n : ℕ) : ![a,b,0] + n • Side.axis.normal = ![a+n,b,0] := by
    ext k; fin_cases k <;> simp [Side.normal]
  have hq (a b : ℤ) (n : ℕ) : ![a,b,0] + n • Side.diagonal.normal = ![a+n,b+n,0] := by
    ext k; fin_cases k <;> simp [Side.normal]
  have e1 : F ![(t:ℤ),-1,0] = F ![(t:ℤ),1,0] := hf _ _ (.refl _) ![1,-1,1]
    (by intro k; fin_cases k <;> simp) (by ext k; fin_cases k <;> simp [motion])
  have e2 : F ![(t:ℤ),0,1] = F ![(t:ℤ),1,0] := hf _ _ (Equiv.swap 1 2) ![1,1,1]
    (by intro k; fin_cases k <;> simp)
    (by ext k; fin_cases k <;> simp [motion,Equiv.swap_apply_of_ne_of_ne])
  have e3 : F ![(t:ℤ),0,-1] = F ![(t:ℤ),1,0] := hf _ _ (Equiv.swap 1 2) ![1,1,-1]
    (by intro k; fin_cases k <;> simp)
    (by ext k; fin_cases k <;> simp [motion,Equiv.swap_apply_of_ne_of_ne])
  have e4 : F ![(t:ℤ)+1,-1,0] = F ![(t:ℤ)+1,1,0] := hf _ _ (.refl _) ![1,-1,1]
    (by intro k; fin_cases k <;> simp) (by ext k; fin_cases k <;> simp [motion])
  have hl : lap F (Decay.axis t) = 6 * F ![(t:ℤ),0,0] - F ![(t:ℤ)+1,0,0] - F ![(t:ℤ)-1,0,0] -
      F ![(t:ℤ),1,0] - F ![(t:ℤ),-1,0] - F ![(t:ℤ),0,1] - F ![(t:ℤ),0,-1] := by
    have h (x y : Site) (h : x = y) : F x = F y := congrArg F h
    simp only [lap,Fin.sum_univ_three]
    rw [h (Decay.axis t) ![(t:ℤ),0,0] (by ext k; fin_cases k <;> simp [axis_eq,step]),
      h (Decay.axis t + step 0) ![(t:ℤ)+1,0,0] (by ext k; fin_cases k <;> simp [axis_eq,step]),
      h (Decay.axis t - step 0) ![(t:ℤ)-1,0,0] (by ext k; fin_cases k <;> simp [axis_eq,step]),
      h (Decay.axis t + step 1) ![(t:ℤ),1,0] (by ext k; fin_cases k <;> simp [axis_eq,step]),
      h (Decay.axis t - step 1) ![(t:ℤ),-1,0] (by ext k; fin_cases k <;> simp [axis_eq,step]),
      h (Decay.axis t + step 2) ![(t:ℤ),0,1] (by ext k; fin_cases k <;> simp [axis_eq,step]),
      h (Decay.axis t - step 2) ![(t:ℤ),0,-1] (by ext k; fin_cases k <;> simp [axis_eq,step])]
    ring
  simp only [hp,hq] at ha hb hg
  norm_num at ha hb hg
  rw [show (t:ℤ)-1+2 = t+1 by ring] at ha hb hg
  rw [e1,e4] at hb
  rw [hl,e1,e2,e3]
  set A := F ![(t:ℤ)-1,0,0] - 2 * F ![(t:ℤ),0,0] + F ![(t:ℤ)+1,0,0]
  set B := F ![(t:ℤ)-1,-1,0] - 2 * F ![(t:ℤ),1,0] + F ![(t:ℤ)+1,1,0]
  set H := F ![(t:ℤ)-1,-1,0] - 2 * F ![(t:ℤ),0,0] + F ![(t:ℤ)+1,1,0]
  have he : 6 * F ![(t:ℤ),0,0] - F ![(t:ℤ)+1,0,0] - F ![(t:ℤ)-1,0,0] -
      F ![(t:ℤ),1,0] - F ![(t:ℤ),1,0] - F ![(t:ℤ),1,0] - F ![(t:ℤ),1,0] =
      -A - 2 * H + 2 * B := by
    simp only [A,B,H]
    ring
  rw [he]
  have h5 : ((d:ℝ)+1)^2 * |-A - 2 * H + 2 * B| ≤ 5 * w (t/4) := by
    have h6 : |-A - 2 * H + 2 * B| ≤ |A| + 2 * |H| + 2 * |B| := by
      refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ?_)
      · rw [abs_neg,abs_mul,abs_two]
      · rw [abs_mul,abs_two]
    nlinarith [mul_le_mul_of_nonneg_left h6 hd.le]
  have hr : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have h7 : (t:ℝ)^2 / 256 ≤ ((d:ℝ)+1)^2 := by
    have h8 : (t:ℝ) / 16 ≤ (d:ℝ)+1 := by
      rw [div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : t ≤ (t/16+1) * 16)
    calc (t:ℝ)^2 / 256 = ((t:ℝ)/16)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h8 2
  have h9 := (mul_le_mul_of_nonneg_right h7 (abs_nonneg _)).trans h5
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
