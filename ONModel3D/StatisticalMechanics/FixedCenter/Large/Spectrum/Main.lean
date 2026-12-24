module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum.Window

/-! The average curvature of the alternating table in a cube. Its leading
term is the stiffness at one corner frequency, with coefficient one,
center/frequency.md, lines 80–97. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum

open Filter PhaseDiagram
open Angle (cube core)
open Fold (square period)

variable {P m d L L' K q : ℕ}

theorem average_jump_le {F G H : Site → ℝ} {v : Site} {a b : ℝ}
    (h : ∀ x, jump F v x ≤ G x + H x) (hG : average P G ≤ a) (hH : average P H ≤ b) :
    average P (jump F v) ≤ a + b := by
  refine (average_mono h).trans ?_
  rw [average_add]
  exact add_le_add hG hH

section Density

variable (hP0 : 0 < P) (hK : 0 < K) (hL : 0 < L) (hL' : 0 < L') (hP : period L L' K ∣ P)
include hP0 hK hL hL' hP

/-- The two transverse differences of one part of the table. -/
theorem average_transverse (k : Fin 3) (hk : k = 0 ∨ k = 1) (h : ℕ) :
    average P (fun x => energy (move (Pi.single (Equiv.swap 0 1 k) (h : ℤ))
        (window (core m d) (part L L' K k) x) - window (core m d) (part L L' K k) x)) +
      average P (fun x => energy (move (Pi.single 2 (h : ℤ))
        (window (core m d) (part L L' K k) x) - window (core m d) (part L L' K k) x)) ≤
      h * (4 * (width m d)^3 * (1 / K + 1 / L + 1 / L') + 4 * (width m d)^2) := by
  have hp := part_periodic (k := k) hK hP
  have hb : ∀ x, |part L L' K k x| ≤ 1 := abs_part_le k
  have hs (l : Fin 3) : (Pi.single l (h : ℤ) : Site) = (h : ℤ) • axis l := by
    funext i
    simp [Pi.single_apply]
  have hj1 : average P (jump (part L L' K k) (axis (Equiv.swap 0 1 k))) ≤ 1 / K + 1 / L := by
    rcases hk with rfl | rfl
    · rw [Equiv.swap_apply_left]
      exact average_jump_le (jump_zero_one hK hL)
        (average_layer hP0 hK (dvd_period.1.trans hP)) (average_wave hP0 hK hL hP)
    · rw [Equiv.swap_apply_right]
      exact average_jump_le (jump_one_zero hK hL)
        (average_layer hP0 hK (dvd_period.1.trans hP)) (average_mirror hP0 hK hL hP)
  have hj2 : average P (jump (part L L' K k) (axis 2)) ≤ 1 / L' :=
    (average_mono (jump_last hL' k hk)).trans (average_last hP0 hL' (dvd_period.2.2.trans hP))
  have e (l : Fin 3) := average_move_le (m := m) (d := d) hP0 hb hb hp hp l h
  have a (l : Fin 3) := average_sub_sq_le hP0 hp hb (axis l) h
  have e1 := e (Equiv.swap 0 1 k)
  have e2 := e 2
  have a1 := a (Equiv.swap 0 1 k)
  have a2 := a 2
  simp only [hs] at e1 e2 ⊢
  have hw : (0:ℝ) ≤ (width m d)^3 := by positivity
  have hh : (0:ℝ) ≤ 4 * h := by positivity
  have b1 := mul_le_mul_of_nonneg_left (a1.trans (mul_le_mul_of_nonneg_left hj1 hh)) hw
  have b2 := mul_le_mul_of_nonneg_left (a2.trans (mul_le_mul_of_nonneg_left hj2 hh)) hw
  linarith only [e1,e2,b1,b2]

omit hL hL' in
/-- The first part hardly changes along its own direction. -/
theorem average_along (h : ℕ) :
    average P (fun x => energy (move (Pi.single 0 (h : ℤ))
      (window (core m d) (part L L' K 0) x) - window (core m d) (part L L' K 0) x)) ≤
      h * (4 * (width m d)^3 / K + 2 * (width m d)^2) := by
  have hp := part_periodic (k := 0) hK hP
  have hb : ∀ x, |part L L' K 0 x| ≤ 1 := abs_part_le 0
  have hs : (Pi.single 0 (h : ℤ) : Site) = (h : ℤ) • axis 0 := by
    funext i
    simp [Pi.single_apply]
  have hj : average P (jump (part L L' K 0) (axis 0)) ≤ 1 / K :=
    (average_mono (jump_zero_zero hK)).trans (average_layer hP0 hK (dvd_period.1.trans hP))
  have e := average_move_le (m := m) (d := d) hP0 hb hb hp hp 0 h
  have a := average_sub_sq_le hP0 hp hb (axis 0) h
  simp only [hs] at e ⊢
  have hw : (0:ℝ) ≤ (width m d)^3 := by positivity
  have hh : (0:ℝ) ≤ 4 * h := by positivity
  have b := mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left hj hh)) hw
  have he : (width m d : ℝ)^3 * (4 * h * (1 / K)) + 2 * h * (width m d)^2 =
      h * (4 * (width m d)^3 / K + 2 * (width m d)^2) := by ring
  linarith only [e,b,he]

omit hL' in
/-- The second part changes its sign after a half period of the first wave. -/
theorem average_reverse :
    average P (fun x => energy (move (Pi.single 0 (L : ℤ))
      (window (core m d) (part L L' K 1) x) + window (core m d) (part L L' K 1) x)) ≤
      L * (4 * (width m d)^3 / K + 2 * (width m d)^2) := by
  let F := part L L' K 1
  let G (x : Site) : ℝ := -F x
  have hp : Periodic P F := part_periodic (k := 1) hK hP
  have hpG : Periodic P G := hp.comp Neg.neg
  have hb : ∀ x, |F x| ≤ 1 := abs_part_le 1
  have hbG : ∀ x, |G x| ≤ 1 := fun x => (abs_neg _).trans_le (hb x)
  have hw0 (x : Site) : window (core m d) G x = -window (core m d) F x := by
    ext y
    rw [Finsupp.neg_apply,window_apply,window_apply]
    split_ifs
    · rfl
    · rw [neg_zero]
  have hc (x : Site) : (F (x + Pi.single 0 (L : ℤ)) - G x)^2 ≤
      4 * ∑ s ∈ Finset.range L, hit K (x 0 + x 1 + s + 1) := by
    by_cases hs : ∀ s < L, ¬(K : ℤ) ∣ x 0 + x 1 + s + 1
    · have hi (s : ℕ) (hsL : s ≤ L) : (x 0 + x 1 + s) / (K : ℤ) = layerIndex K x := by
        induction s with
        | zero => rw [Nat.cast_zero,add_zero]; rfl
        | succ s ih =>
            rw [Nat.cast_succ,← add_assoc,div_succ hK (hs s (by omega)),ih (by omega)]
      have hl : layerIndex K (x + Pi.single 0 (L : ℤ)) = layerIndex K x := by
        rw [← hi L le_rfl,layerIndex]
        congr 1
        simp
        ring
      have h0 : (x + (Pi.single 0 (L : ℤ) : Site)) 0 = x 0 + L := by simp
      have h2 : (x + (Pi.single 0 (L : ℤ) : Site)) 2 = x 2 := by simp
      have hz : F (x + Pi.single 0 (L : ℤ)) - G x = 0 := by
        simp only [F,G]
        rw [part_one,part_one,hl,h0,h2]
        split_ifs
        · ring
        · rw [show (layerIndex K x / 2 + 1) * K - (x 0 + L) =
            (layerIndex K x / 2 + 1) * K - x 0 - L by ring,square_half hL]
          ring
      rw [hz,zero_pow two_ne_zero]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => hit_nonneg _ _)
    · push Not at hs
      obtain ⟨s,hsL,hd⟩ := hs
      have h2 := Finset.single_le_sum (f := fun s : ℕ => hit K (x 0 + x 1 + s + 1))
        (fun s _ => hit_nonneg K _) (Finset.mem_range.mpr hsL)
      have h1 : hit K (x 0 + x 1 + s + 1) = 1 := ite_eq_left hd
      rw [h1] at h2
      linarith only [square_sub_le (hb (x + Pi.single 0 (L : ℤ))) (hbG x),h2]
  have hq : Periodic P fun x => hit K (x 0 + x 1 + 1) := hit_periodic fun x z => by
    obtain ⟨c,rfl⟩ := dvd_period.1.trans hP
    refine ⟨c * (z 0 + z 1),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  have hav : average P (fun x => ∑ s ∈ Finset.range L, hit K (x 0 + x 1 + s + 1)) ≤ L * (1/K) := by
    rw [average_sum (X := ℕ) (Finset.range L) fun s x => hit K (x 0 + x 1 + s + 1)]
    refine (Finset.sum_le_card_nsmul _ _ (1/K : ℝ) fun s _ => ?_).trans_eq (by
      rw [Finset.card_range,nsmul_eq_mul])
    have hsh := average_shift hP0 hq ((s : ℤ) • axis 0)
    refine le_trans (le_of_eq ?_) (hsh.trans_le (average_layer hP0 hK (dvd_period.1.trans hP)))
    congr 1
    funext x
    congr 1
    simp
    ring
  have e := average_move_le (m := m) (d := d) hP0 hb hbG hp hpG 0 L
  have a : average P (fun x => (F (x + Pi.single 0 (L : ℤ)) - G x)^2) ≤ 4 * (L * (1/K)) := by
    refine (average_mono hc).trans ?_
    rw [average_mul]
    exact mul_le_mul_of_nonneg_left hav (by norm_num)
  have hw : (0:ℝ) ≤ (width m d)^3 := by positivity
  have b := mul_le_mul_of_nonneg_left a hw
  simp only [hw0,sub_neg_eq_add] at e
  have he : (width m d : ℝ)^3 * (4 * (L * (1 / K))) + 2 * L * (width m d)^2 =
      L * (4 * (width m d)^3 / K + 2 * (width m d)^2) := by ring
  linarith only [e,b,he]

end Density

/-- The table seen from a point, restricted to a cube. -/
def view (B : Finset Site) (L L' K : ℕ) (x : Site) : Table :=
  lift 0 (window B (part L L' K 0) x) + lift 1 (window B (part L L' K 1) x)

theorem view_energy (B : Finset Site) (x : Site) :
    energy (window B (part L L' K 0) x) + energy (window B (part L L' K 1) x) = B.card := by
  rw [energy_window,energy_window,← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun y _ => part_sq (x + y),Finset.sum_const,nsmul_eq_mul,mul_one]

theorem two_mul_size_le {X Y : Type*} (f : X →₀ ℝ) (g : Y →₀ ℝ) {μ : ℝ} (hμ : 0 < μ) :
    2 * (size f * size g) ≤ μ * energy f + energy g / μ := by
  have hf : size f^2 = energy f := Real.sq_sqrt (energy_nonneg f)
  have hg : size g^2 = energy g := Real.sq_sqrt (energy_nonneg g)
  have h : 0 ≤ (μ * size f - size g)^2 / μ := by positivity
  have he : (μ * size f - size g)^2 / μ = μ * size f^2 + size g^2 / μ -
      2 * (size f * size g) := by
    field_simp
    ring
  rw [he,hf,hg] at h
  linarith only [h]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Spectrum
end
