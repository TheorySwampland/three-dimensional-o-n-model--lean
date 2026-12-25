module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near.AnalyticFace

/-! The strong prediction at single outer points for lattice functions, arrival/flux.md (1):
Green's identity against the Newton kernel at the point minus the multiple of the cutoff
with the same value near the origin. The Laplacian of the Newton kernel isolates the value at
the point, and the window removes the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near

open Finset
open Infrared (step)
open Radial (rad lap newton shell)
open Ratio (wave)
open Point (tilt)

variable {g : Site → ℝ} {n r L : ℕ} {x y : Site}

/-- The first moment of the Laplacian of the Newton kernel is finite. -/
theorem summable_moment : Summable fun z => rad z * lap newton z := by
  refine Radial.summable_shell
    (fun z => mul_nonneg (Nat.cast_nonneg _) (Radial.lap_newton_nonneg z))
    (summable_geometric_two.mul_left (125 * 108800)) fun k => ?_
  refine (sum_le_card_nsmul _ _ (108800 / 16 ^ k) fun x hx => ?_).trans ?_
  · have h1 : (rad x : ℝ) ≤ 2 * 2 ^ k := by
      have := (Radial.mem_shell.mp hx).2.le
      rw [pow_succ, mul_comm] at this
      exact_mod_cast this
    refine (mul_le_mul h1 (Radial.sum_shell_lap_newton k x hx) (Radial.lap_newton_nonneg x)
      (by positivity)).trans_eq ?_
    rw [show (32 : ℝ) = 2 * 16 by norm_num, mul_pow]
    field_simp
    norm_num
  · rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Radial.card_shell k) (by positivity)).trans_eq ?_
    rw [show (16 : ℝ) = 8 * 2 by norm_num, mul_pow, one_div_pow]
    field_simp

/-- The first moment of the Laplacian of the Newton kernel. -/
def spread : ℝ := ∑' z, rad z * lap newton z

theorem spread_nonneg : 0 ≤ spread :=
  tsum_nonneg fun z => mul_nonneg (Nat.cast_nonneg _) (Radial.lap_newton_nonneg z)

theorem spread_le (S : Finset Site) (y : Site) :
    ∑ x ∈ S, lap newton (x - y) * rad (x - y) ≤ spread := by
  classical
  rw [← sum_image (f := fun z => lap newton z * rad z) (g := fun x => x - y)
    fun _ _ _ _ he => sub_left_injective he]
  simp only [mul_comm (lap newton _)]
  exact summable_moment.sum_le_tsum _ fun z _ =>
    mul_nonneg (Nat.cast_nonneg _) (Radial.lap_newton_nonneg z)

/-- Differences from the value at the point. -/
theorem gap (hr : 1 ≤ r) (h1 : 4 * r ≤ rad y) (hx : r ≤ rad x)
    (hg : ∀ x, r ≤ rad x → |g x| ≤ 1 / rad x)
    (hs : ∀ x k, r ≤ rad x → |g (x + step k) - g x| ≤ 1 / (rad x : ℝ) ^ 2) :
    |g y - g x| ≤ 4 / (r * rad y) * rad (x - y) := by
  have hr0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1' : 4 * (r : ℝ) ≤ rad y := by exact_mod_cast h1
  have hy : 0 < (rad y : ℝ) := by linarith
  by_cases hz : 2 * rad (x - y) ≤ rad y
  · have h := Radial.path (f := g) (y := y) (r := rad (x - y)) (b := 4 / (rad y : ℝ) ^ 2)
      (by positivity) (fun w k hw => by
        have h2 := (rad_split w y).2
        refine (hs w k (by omega)).trans ?_
        have h3 : (rad y : ℝ) ≤ 2 * rad w := by exact_mod_cast (by omega : rad y ≤ 2 * rad w)
        rw [div_le_div_iff₀ (pow_pos (by linarith) 2) (by positivity)]
        nlinarith) (x - y) le_rfl
    rw [add_sub_cancel, abs_sub_comm] at h
    refine h.trans ?_
    have h4 : 12 / (rad y : ℝ) ^ 2 ≤ 4 / (r * rad y) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc _ = 12 / (rad y : ℝ) ^ 2 * rad (x - y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
  · have hz' : (rad y : ℝ) ≤ 2 * rad (x - y) := by
      exact_mod_cast (by omega : rad y ≤ 2 * rad (x - y))
    have hx' : (r : ℝ) ≤ rad x := by exact_mod_cast hx
    have h2 : |g x| ≤ 1 / r := (hg x hx).trans (one_div_le_one_div_of_le (by positivity) hx')
    have h3 : |g y| ≤ 1 / r :=
      (hg y (by omega)).trans (one_div_le_one_div_of_le (by positivity) (by linarith))
    calc |g y - g x| ≤ 1 / r + 1 / r := (abs_sub _ _).trans (add_le_add h3 h2)
      _ = 4 / (r * rad y) * (rad y / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr; linarith

/-- The reading of a window is a sum over the ring. -/
theorem wave_ring (h2 : 8 * r ≤ 2 ^ n) (h3 : 2 ^ (n + 2) ≤ L) (hr : 1 ≤ r) :
    (wave n).sum (fun x c => c * g x) = ∑ x ∈ ring r L, wave n x * g x := by
  refine Finsupp.sum_of_support_subset _ (fun x hx => ?_) _ fun x _ => zero_mul _
  have h4 := Radial.mem_box_iff.mp (Ratio.Far.wave_support n hx)
  rw [Finsupp.mem_support_iff, Ratio.Far.wave_apply] at hx
  have h5 := not_le.mp fun h => hx (Ratio.Far.lap_half_near h)
  exact mem_ring.mpr ⟨by omega, by omega⟩

/-- The value at the point from its four errors. -/
theorem value {a η : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hη : 0 ≤ η) (hr : 1 ≤ r)
    (h1 : 4 * r ≤ rad y) (h2 : 8 * r ≤ 2 ^ n) (h3 : 2 ^ (n + 2) ≤ L) (h4 : 2 * rad y ≤ L)
    (hy : a * 2 ^ n ≤ rad y) (hg : ∀ x, r ≤ rad x → |g x| ≤ 1 / rad x)
    (hs : ∀ x k, r ≤ rad x → |g (x + step k) - g x| ≤ 1 / (rad x : ℝ) ^ 2)
    (hl : ∀ x, r ≤ rad x → |lap g x| ≤ η / (rad x : ℝ) ^ 3)
    (hw : (wave n).sum (fun x c => c * g x) = 0) :
    lap newton 0 * |g y| ≤ 19800 / L + 134400 * r / (rad y : ℝ) ^ 2 +
      η * (144000 / (a ^ 2 * 2 ^ n)) + 4 / (r * rad y) * spread := by
  have hn : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hn1 := Nat.one_le_two_pow (n := n + 1)
  have hK := Radial.lap_newton_nonneg
  set A := ring r L
  have e1 : |∑ x ∈ A, (lap (tilt n y) x * g x - tilt n y x * lap g x)| ≤
      19800 / L + 134400 * r / (rad y : ℝ) ^ 2 :=
    (green_ring (tilt n y) g (by omega)).trans (add_le_add
      (face_outer (by omega) h4 (by omega) hg hs) (face_inner hr h1 h2 hg hs))
  have e2 : |∑ x ∈ A, tilt n y x * lap g x| ≤ η * (144000 / (a ^ 2 * 2 ^ n)) := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun x hx => ?_)
      ((mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (Point.tilt_sum ha ha1 hy A) hη)))
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_left (hl x (mem_ring.mp hx).1.le) (abs_nonneg _)).trans_eq ?_
    ring
  have e3 : ∑ x ∈ A, lap newton (x - y) * g x =
      ∑ x ∈ A, (lap (tilt n y) x * g x - tilt n y x * lap g x) +
        ∑ x ∈ A, tilt n y x * lap g x := by
    rw [wave_ring h2 h3 hr] at hw
    rw [← sum_add_distrib]
    calc _ = ∑ x ∈ A, lap newton (x - y) * g x - 2 * newton y * ∑ x ∈ A, wave n x * g x := by
          rw [hw, mul_zero, sub_zero]
      _ = _ := by
          rw [mul_sum, ← sum_sub_distrib]
          exact sum_congr rfl fun x _ => by rw [Point.lap_tilt]; ring
  have e4 : |∑ x ∈ A, lap newton (x - y) * (g y - g x)| ≤ 4 / (r * rad y) * spread := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun x hx => ?_)
      ((mul_sum _ _ _).symm.trans_le
        (mul_le_mul_of_nonneg_left (spread_le A y) (by positivity))))
    rw [abs_mul, abs_of_nonneg (hK _)]
    refine (mul_le_mul_of_nonneg_left (gap hr h1 (mem_ring.mp hx).1.le hg hs) (hK _)).trans_eq ?_
    ring
  have e5 : lap newton 0 * |g y| ≤ |∑ x ∈ A, lap newton (x - y) * g y| := by
    rw [← sum_mul, abs_mul, abs_of_nonneg (sum_nonneg fun x _ => hK _)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have h := single_le_sum (f := fun x => lap newton (x - y)) (fun x _ => hK _)
      (mem_ring.mpr ⟨by omega, by omega⟩ : y ∈ A)
    simpa using h
  have e6 : ∑ x ∈ A, lap newton (x - y) * g y =
      ∑ x ∈ A, lap newton (x - y) * g x + ∑ x ∈ A, lap newton (x - y) * (g y - g x) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [e6, e3] at e5
  refine e5.trans ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) e4))
  exact add_le_add e1 e2

/-- An almost harmonic function of Newton size with vanishing reading by the window at one
scale is small at that scale. -/
theorem analytic : Analytic := by
  intro a₀ b ε ha₀ hε
  obtain ⟨a, ha, ha1, haa⟩ : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ a ≤ a₀ :=
    ⟨min a₀ 1, lt_min ha₀ one_pos, min_le_right _ _, min_le_left _ _⟩
  have hK := Radial.lap_newton_pos 0
  set K := lap newton 0
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ 4 * δ = K * ε := ⟨K * ε / 4, by positivity, by ring⟩
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt (134400 / (a ^ 2 * δ) + 8 / a) (one_lt_two (α := ℝ))
  obtain ⟨m₀, hm⟩ := pow_unbounded_of_one_lt (4 * spread / (a * δ)) (one_lt_two (α := ℝ))
  have hM1 : 134400 / (a ^ 2 * δ) < 2 ^ M :=
    lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hM
  have hM2 : 8 / a < 2 ^ M := lt_of_le_of_lt (le_add_of_nonneg_left (by positivity)) hM
  rw [div_lt_iff₀ (by positivity)] at hM1 hM2 hm
  refine ⟨a ^ 2 * δ / 144000, by positivity, M, m₀, fun p hp n hn g hg hs hl hw y hy _ => ?_⟩
  have hR : (0 : ℝ) < 2 ^ n := by positivity
  have hP : (0 : ℝ) < 2 ^ p := by positivity
  have hpn : (2 : ℝ) ^ M * 2 ^ p ≤ 2 ^ n := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two (by omega)
  have hy : a * 2 ^ n ≤ rad y := (mul_le_mul_of_nonneg_right haa hR.le).trans hy
  have hY : 0 < (rad y : ℝ) := lt_of_lt_of_le (by positivity) hy
  have h8 : 8 * (2 : ℝ) ^ p ≤ a * 2 ^ n := by nlinarith
  have h1 : 4 * 2 ^ p ≤ rad y := by
    have : 4 * (2 : ℝ) ^ p ≤ rad y := by linarith
    exact_mod_cast this
  have h2 : 8 * 2 ^ p ≤ 2 ^ n := by
    have : 8 * (2 : ℝ) ^ p ≤ 2 ^ n := by nlinarith
    exact_mod_cast this
  obtain ⟨l, hl0⟩ := exists_nat_gt (19800 * 2 ^ n / δ)
  have h := value (L := l + 2 ^ (n + 2) + 2 * rad y) ha ha1 (by positivity) Nat.one_le_two_pow h1 h2
    ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _) hy hg hs hl hw
  have e1 : 19800 / ((l + 2 ^ (n + 2) + 2 * rad y : ℕ) : ℝ) ≤ δ / 2 ^ n := by
    rw [div_lt_iff₀ hδ] at hl0
    push_cast
    rw [div_le_div_iff₀ (by positivity) hR]
    nlinarith [mul_pos hδ hY, mul_pos hδ (pow_pos (two_pos (α := ℝ)) (n + 2))]
  have e2 : 134400 * ((2 ^ p : ℕ) : ℝ) / (rad y : ℝ) ^ 2 ≤ δ / 2 ^ n := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) hR]
    have h5 : (a * 2 ^ n) ^ 2 ≤ (rad y : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hy 2
    calc 134400 * (2 : ℝ) ^ p * 2 ^ n ≤ 2 ^ M * (a ^ 2 * δ) * 2 ^ p * 2 ^ n := by gcongr
      _ = a ^ 2 * δ * (2 ^ M * 2 ^ p) * 2 ^ n := by ring
      _ ≤ a ^ 2 * δ * 2 ^ n * 2 ^ n := by gcongr
      _ = δ * (a * 2 ^ n) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have e3 : a ^ 2 * δ / 144000 * (144000 / (a ^ 2 * 2 ^ n)) = δ / 2 ^ n := by field_simp
  have e4 : 4 / (((2 ^ p : ℕ) : ℝ) * rad y) * spread ≤ δ / 2 ^ n := by
    push_cast
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hR]
    have h5 : (2 : ℝ) ^ m₀ ≤ 2 ^ p := pow_le_pow_right₀ one_le_two hp
    calc 4 * spread * 2 ^ n ≤ 2 ^ m₀ * (a * δ) * 2 ^ n := by gcongr
      _ ≤ 2 ^ p * (a * δ) * 2 ^ n := by gcongr
      _ = δ * (2 ^ p * (a * 2 ^ n)) := by ring
      _ ≤ _ := by gcongr
  have e5 : K * |g y| ≤ K * (ε / 2 ^ n) := by
    calc _ ≤ δ / 2 ^ n + δ / 2 ^ n + δ / 2 ^ n + δ / 2 ^ n := by linarith
      _ = 4 * δ / 2 ^ n := by ring
      _ = _ := by rw [hδ']; ring
  exact le_of_mul_le_mul_left e5 hK

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Near
end
