module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional.Strip

/-!
# Two spins of different components on a normal line

Rotate the spins in a large box behind the mirror. The far face is summable
because the normal bond decays faster than the inverse square. The side
faces disappear first, as their distance is sent to infinity at fixed depth.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional

open Filter QFTInfra.Foundation
open scoped Topology

variable {E D : Word → ℝ} {g q : ℝ}

/-- One spin and its mirror image. -/
def double (p : Point 2) : Word := spinAt 0 p + spinAt 0 (mirror p)

theorem mirror_ne {p : Point 2} (hp : 0 < p 0) : p ≠ mirror p := by
  intro h
  have h₀ := congrFun h 0
  rw [mirror_zero_coord] at h₀
  linarith only [h₀, hp]

theorem double_separated {p : Point 2} (hp : 0 < p 0) : Separated (double p) := by
  refine separated_add.mpr ⟨separated_spinAt _ _, separated_spinAt _ _, ?_⟩
  intro a ha b hb
  rw [Multiset.mem_singleton.mp ha, Multiset.mem_singleton.mp hb]
  exact mirror_ne hp

/-- The sum over the shells of the far face. -/
theorem shell_sum (hg : 1 < g) (H : ℝ) (hH : 0 < H) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), (2 ^ i * H) ^ 2 * (2 ^ i * H / 2) ^ (-(1 + g)) ≤
      2 ^ (1 + g) * (1 - 2 ^ (1 - g))⁻¹ * H ^ (1 - g) := by
  have hq : (2 : ℝ) ^ (1 - g) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hq₀ : (0 : ℝ) < 2 ^ (1 - g) := by positivity
  have hterm (i : ℕ) : (2 ^ i * H) ^ 2 * (2 ^ i * H / 2) ^ (-(1 + g)) =
      2 ^ (1 + g) * H ^ (1 - g) * (2 ^ (1 - g)) ^ i := by
    have hx : (0 : ℝ) < 2 ^ i * H := by positivity
    rw [Real.div_rpow hx.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul,
      ← mul_assoc, ← Real.rpow_two, ← Real.rpow_add hx, show 2 + -(1 + g) = 1 - g by ring,
      Real.mul_rpow (by positivity) hH.le, ← Real.rpow_natCast 2 i, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_natCast (2 ^ (1 - g)) i, ← Real.rpow_mul zero_le_two, mul_comm (i : ℝ)]
    ring
  simp only [hterm]
  rw [← Finset.mul_sum]
  have hs := (summable_geometric_of_lt_one hq₀.le hq).sum_le_tsum (Finset.range (N + 1))
    fun i _ => by positivity
  rw [tsum_geometric_of_lt_one hq₀.le hq] at hs
  calc
    _ ≤ 2 ^ (1 + g) * H ^ (1 - g) * (1 - 2 ^ (1 - g))⁻¹ :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by ring

theorem coordinate_norm (s t r : ℝ) :
    |s| ≤ ‖(![s, t, r] : Point 2)‖ ∧ |t| ≤ ‖(![s, t, r] : Point 2)‖ ∧
      |r| ≤ ‖(![s, t, r] : Point 2)‖ :=
  ⟨norm_le_pi_norm (![s, t, r] : Point 2) 0, norm_le_pi_norm (![s, t, r] : Point 2) 1,
    norm_le_pi_norm (![s, t, r] : Point 2) 2⟩

theorem face_bound (hE : Mean E) (h : Source E D g q) {p : Point 2} (hp : 0 < p 0) :
    ∃ A B H₀ : ℝ, 0 < H₀ ∧ ∀ H : ℝ, H₀ ≤ H → ∀ N : ℕ,
      |D (spinAt 0 (mirror p) + spinAt 1 p)| ≤
        A * H ^ (1 - g) + B * H * (2 ^ N * H) ^ (1 - g) := by
  have hg := h.even_power
  have hs := double_separated hp
  have hm : Magnetic (double p) := (magnetic_spinAt _ _).add (magnetic_spinAt _ _)
  have he : Even (Multiset.card (double p)) := ⟨1, rfl⟩
  have hn : E (double p) ≠ 0 := hE.pair 0 p (mirror p) (mirror_ne hp)
  obtain ⟨r, hr, hPr⟩ := exists_extent (double p)
  obtain ⟨C₁, R₁, hC₁, hR₁, h₁⟩ := normal_decay hE h hm hs he hn
  obtain ⟨C₂, R₂, hC₂, hR₂, h₂⟩ := bond_decay h hm hs he
  obtain ⟨C, hC, hw⟩ := h.ward
  let c : ℝ := 2 ^ (1 + g) * (1 - 2 ^ (1 - g))⁻¹
  let H₀ : ℝ := 2 * (R₁ + R₂ + r + 1 + 2 * (p 0 + |p 1| + |p 2|))
  have hH₀ : 0 < H₀ := by positivity
  refine ⟨C * (C₁ * c), C * C₂, H₀, hH₀, fun H hH N => ?_⟩
  have hHp : 0 < H := hH₀.trans_le hH
  have ha₁ := abs_nonneg (p 1)
  have ha₂ := abs_nonneg (p 2)
  have hH' : 2 * (R₁ + R₂ + r + 1 + 2 * (p 0 + |p 1| + |p 2|)) ≤ H := hH
  have hnormal (z : Point 2) (hz : H / 2 ≤ ‖z‖) :
      |D (bondAt 0 z + double p)| ≤ C₁ * ‖z‖ ^ (-(1 + g)) := by
    have hv := move_bond h hs hPr (x := 0) (y := z)
      (by rw [zero_sub, norm_neg]; linarith only [hz, hH', hR₁, hR₂, hr, hp, ha₁, ha₂])
    rw [shift_zero, zero_sub] at hv
    rw [hv]
    have hb := h₁ (-z) (by rw [norm_neg]; linarith only [hz, hH', hR₂, hr, hp, ha₁, ha₂])
    rwa [norm_neg] at hb
  have hpow (i : ℕ) : 0 < (2 : ℝ) ^ i * H := by positivity
  have hone (i : ℕ) : H ≤ 2 ^ i * H := le_mul_of_one_le_left hHp.le (one_le_pow₀ one_le_two)
  have hward := hw p H N hp (by linarith only [hH', hR₁, hR₂, hr, hp, ha₁, ha₂])
    (by linarith only [hH', hR₁, hR₂, hr, hp, ha₁, ha₂])
    (by linarith only [hH', hR₁, hR₂, hr, hp, ha₁, ha₂])
    (fun i => C₁ * (2 ^ i * H / 2) ^ (-(1 + g))) (C₂ * (2 ^ N * H) ^ (-g))
    (fun s t => by
      have ho := h.overlap_bond ![0, s, t] (spinAt 0 p) rfl (magnetic_spinAt _ _)
        (separated_spinAt _ _) (fun a ha => by rw [Multiset.mem_singleton.mp ha]; exact hp)
      rwa [flip_spinAt, add_assoc] at ho)
    (fun i _ s t _ _ hshell => by
      obtain ⟨n₀, n₁, n₂⟩ := coordinate_norm H s t
      have hz : 2 ^ i * H / 2 ≤ ‖(![H, s, t] : Point 2)‖ := by
        rcases hshell with rfl | hl
        · rw [pow_zero, one_mul]
          exact (half_le_self hHp.le).trans ((le_abs_self H).trans n₀)
        · have hmax : max |s| |t| ≤ ‖(![H, s, t] : Point 2)‖ := max_le n₁ n₂
          linarith only [hl, hmax]
      have hz' : H / 2 ≤ ‖(![H, s, t] : Point 2)‖ :=
        (div_le_div_of_nonneg_right (hone i) zero_le_two).trans hz
      exact (hnormal _ hz').trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by have := hpow i; positivity) hz (by linarith)) hC₁.le))
    (fun s t r' _ _ _ hr' => by
      have hside (i : Fin 3) (z : Point 2) (hz : 2 ^ N * H ≤ ‖z‖) :
          |D (bondAt i z + double p)| ≤ C₂ * (2 ^ N * H) ^ (-g) :=
        (h₂ i z (by linarith only [hz, hone N, hH', hR₁, hR₂, hr, hp, ha₁, ha₂])).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (hpow N) hz (by linarith)) hC₂.le)
      exact ⟨hside 1 _ (hr'.symm.le.trans (coordinate_norm s r' t).2.1),
        hside 2 _ (hr'.symm.le.trans (coordinate_norm s t r').2.2)⟩)
  refine hward.trans ?_
  have hsum := shell_sum hg H hHp N
  have hrew : ∑ i ∈ Finset.range (N + 1), (2 ^ i * H) ^ 2 *
      (C₁ * (2 ^ i * H / 2) ^ (-(1 + g))) =
      C₁ * ∑ i ∈ Finset.range (N + 1), (2 ^ i * H) ^ 2 * (2 ^ i * H / 2) ^ (-(1 + g)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hlast : 2 ^ N * H ^ 2 * (C₂ * (2 ^ N * H) ^ (-g)) =
      C₂ * H * (2 ^ N * H) ^ (1 - g) := by
    rw [sub_eq_add_neg, Real.rpow_add (hpow N), Real.rpow_one]
    ring
  rw [hrew, hlast]
  calc
    _ ≤ C * (C₁ * (c * H ^ (1 - g)) + C₂ * H * (2 ^ N * H) ^ (1 - g)) := by gcongr
    _ = _ := by ring

/-- The two-spin function vanishes along the normal direction. -/
theorem face_zero (hE : Mean E) (h : Source E D g q) {p : Point 2} (hp : 0 < p 0) :
    D (spinAt 0 (mirror p) + spinAt 1 p) = 0 := by
  have hg := h.even_power
  obtain ⟨A, B, H₀, hH₀, hb⟩ := face_bound hE h hp
  have hneg : Tendsto (fun x : ℝ => x ^ (1 - g)) atTop (𝓝 0) := by
    simpa only [neg_sub] using tendsto_rpow_neg_atTop (by linarith : 0 < g - 1)
  have hside (H : ℝ) (hH : H₀ ≤ H) :
      |D (spinAt 0 (mirror p) + spinAt 1 p)| ≤ A * H ^ (1 - g) := by
    have hN : Tendsto (fun N : ℕ => (2 : ℝ) ^ N * H) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (hH₀.trans_le hH)
    have ht := ((hneg.comp hN).const_mul (B * H)).const_add (A * H ^ (1 - g))
    rw [mul_zero, add_zero] at ht
    exact ge_of_tendsto' ht fun N => hb H hH N
  have ht := hneg.const_mul A
  rw [mul_zero] at ht
  have h₀ := ge_of_tendsto ht ((eventually_ge_atTop H₀).mono hside)
  exact abs_eq_zero.mp (le_antisymm h₀ (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Functional
end
