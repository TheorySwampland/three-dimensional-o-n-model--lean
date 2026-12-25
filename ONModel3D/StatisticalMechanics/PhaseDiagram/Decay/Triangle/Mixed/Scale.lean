module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Echo
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Mixed.Form

/-! The two sizes of plateau/spread.md, (1), at one scale: the two pairings cost the
energy, the deficit form after the mean over translations costs the deficit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open MeasureTheory
open Duration (Window two)
open Fourth (cube deficit form green reflect laplace_reflect IsFace)
open Infrared (scalarLaplace)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open Radial (excess)
open Ratio (box_mono)
open Ratio.Trace (slide slide_support)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {w g P f : Window} {n : ℕ} {a b : Site} {A B K : ℝ}

theorem pow_shift (n k : ℕ) : 2 ^ (n + k) = 2 ^ k * 2 ^ n := by rw [pow_add, mul_comm]

/-- The plane of the scale. -/
def plane (n : ℕ) : ℤ := 2 * ((2 ^ (n + 4) : ℕ) : ℤ) - 1

theorem plane_eq (n : ℕ) : plane n = 32 * 2 ^ n - 1 := by
  rw [plane, pow_shift]
  push_cast
  ring

theorem abs_plane_le (n : ℕ) : |plane n| ≤ (32 * 2 ^ n : ℕ) := by
  have : (0:ℤ) < 2 ^ n := by positivity
  rw [plane_eq, abs_le]
  push_cast
  constructor <;> omega

theorem box_low {r : ℕ} (hf : f.support ⊆ box r) : ∀ z ∈ f.support, z 0 ≤ r := fun _ hz =>
  (Ratio.Trace.mem_box.mp (hf hz) 0).2

theorem plateau_box (n : ℕ) : (plateau (n + 8)).support ⊆ box (2049 * 2 ^ n) := fun x hx => by
  have h1 := (plateau_support hx).2
  rw [show n + 8 + 3 = n + 11 by omega, Nat.add_sub_cancel, pow_shift] at h1
  exact Radial.mem_box_iff.mpr (by omega)

theorem plateau_low (n : ℕ) : ∀ x ∈ (plateau (n + 8)).support, x 0 ≤ 5 * 2 ^ n := fun x hx => by
  have h1 := (plateau_support hx).1
  rw [show n + 8 - 6 = n + 2 by omega, Nat.add_sub_cancel, pow_add] at h1
  linarith

theorem abs_plateau_le (l : ℕ) (x : Site) : |plateau l x| ≤ 1 := by
  rw [abs_of_nonneg (plateau_nonneg l x)]
  exact plateau_le_one l x

theorem abs_slide_le {c : ℝ} (hf : ∀ x, |f x| ≤ c) (a x : Site) : |slide a f x| ≤ c := by
  rw [Ratio.Trace.slide_apply]
  exact hf _

theorem abs_reflect_le {c : ℝ} (hf : ∀ x, |f x| ≤ c) (k : Normal) (m : ℤ) (x : Site) :
    |reflect k m f x| ≤ c := by
  rw [Fourth.reflect_apply]
  exact hf _

theorem mass_reflect (k : Normal) (m : ℤ) (f : Window) : mass (reflect k m f) = mass f :=
  mass_map (k.mirror_involutive m).injective f

theorem mass_plateau_le (n : ℕ) : mass (plateau (n + 8)) ≤ (4099 * 2 ^ n) ^ 3 := by
  refine (mass_le_box (plateau_box n) (abs_plateau_le _)).trans ?_
  rw [mul_one]
  have : (1:ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  push_cast
  linarith

variable (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
include h hij

/-- The two pairings of one table. -/
theorem pairings_scale (hG : ∀ k : ℕ, ∀ f g : Window, (∀ x, |f x| ≤ cube (2 ^ k) x) →
      (∀ x, |g x| ≤ cube (2 ^ k) x) → |green i ν f g| ≤ B * 32 ^ k) (hn : 4 ≤ n)
    (hs : g.support ⊆ box (2 * 2 ^ n)) (hm : mass g ≤ A * (2 ^ n) ^ 2)
    (ha : a ∈ box (2 * 2 ^ n)) (hb : b ∈ box (2 * 2 ^ n)) :
    |two i j ν (slide a (scalarLaplace g)) (reflect (.axis 0) (plane n) (slide b (scalarLaplace g))) *
        two i j ν (slide a (plateau (n + 8)))
          (reflect (.axis 0) (plane n) (slide b (plateau (n + 8)))) +
      two i j ν (slide a (scalarLaplace g))
          (reflect (.axis 0) (plane n) (slide b (plateau (n + 8)))) *
        two i j ν (slide a (plateau (n + 8)))
          (reflect (.axis 0) (plane n) (slide b (scalarLaplace g)))| ≤
      A ^ 2 * (2 * B * 32 ^ 12 + 4099 ^ 6 * (750 / 16)) / 1024 * (2 ^ n) ^ 4 *
        excess (charge i j 1 ν) (n + 8 - 6) := by
  have hM : (0:ℤ) < 2 ^ n := by positivity
  have hMn : 0 < 2 ^ n := by positivity
  have hE : |two i j ν (slide a (plateau (n + 8)))
      (reflect (.axis 0) (plane n) (slide b (plateau (n + 8))))| ≤ 2 * (B * 32 ^ (n + 12)) := by
    rw [two_green (Current.signed h).2.1 hij, abs_mul, abs_two]
    have h1 {f : Window} (hf : f.support ⊆ box (2083 * 2 ^ n)) (h1 : ∀ x, |f x| ≤ 1) (x : Site) :
        |f x| ≤ cube (2 ^ (n + 12)) x := by
      have := le_cube (hf.trans (box_mono (s := 2 ^ (n + 12)) (by rw [pow_shift]; omega))) h1 x
      rwa [one_mul] at this
    refine mul_le_mul_of_nonneg_left (hG _ _ _ (h1 ?_ ?_) (h1 ?_ ?_)) zero_le_two
    · exact (slide_support (plateau_box n) ha).trans (box_mono (by omega))
    · exact abs_slide_le (abs_plateau_le _) a
    · exact (reflect_support (slide_support (plateau_box n) hb) (abs_plane_le n)).trans
        (box_mono (by omega))
    · exact abs_reflect_le (abs_slide_le (abs_plateau_le _) b) _ _
  have hD : 2 ≤ 2 ^ (n + 4) := by
    rw [pow_shift]
    omega
  have g1 := slide_low (box_low hs) ha
  have g2 := reflect_high (m := plane n) (slide_low (box_low hs) hb)
  have q1 := slide_low (plateau_low n) ha
  have q2 := reflect_high (m := plane n) (slide_low (plateau_low n) hb)
  have hp := plane_eq n
  have hd {x y : Site} (hx : x 0 ≤ 7 * 2 ^ n) (hy : plane n - 7 * 2 ^ n ≤ y 0) :
      2 ^ (n + 4) ≤ Radial.rad (y - x) ∧ 2 ^ (n + 4) ≤ Radial.rad (x - y) := by
    refine le_rad_sub hx (le_trans ?_ hy)
    rw [pow_shift]
    push_cast
    omega
  push_cast at g1 g2 q1 q2
  have h0 := pairings_le h hij hD (f := slide a g) (f' := reflect (.axis 0) (plane n) (slide b g))
    (q := slide a (plateau (n + 8))) (q' := reflect (.axis 0) (plane n) (slide b (plateau (n + 8))))
    ((mass_slide a g).trans_le hm) ((mass_reflect _ _ _).trans_le ((mass_slide b g).trans_le hm))
    ((mass_slide a _).trans_le (mass_plateau_le n))
    ((mass_reflect _ _ _).trans_le ((mass_slide b _).trans_le (mass_plateau_le n))) hE
    (fun x hx y hy => (hd (by have := g1 x hx; omega) (by have := g2 y hy; omega)).1)
    (fun x hx y hy => (hd (by have := g1 x hx; omega) (by have := q2 y hy; omega)).1)
    (fun x hx y hy => (hd (by have := q1 y hy; omega) (by have := g2 x hx; omega)).2)
  rw [← laplace_slide, ← laplace_reflect (.axis 0), ← laplace_slide] at h0
  have hK := energy_le (s := 6) (l := n + 8) (t := 2 ^ (n + 4)) h i j (by omega)
    (Nat.pow_le_pow_right two_pos (by omega))
  have hB : 0 ≤ B * 32 ^ (n + 12) := by
    have := (abs_nonneg _).trans hE
    linarith
  refine h0.trans ((mul_le_mul_of_nonneg_left hK (by positivity)).trans_eq ?_)
  have h32 (k : ℕ) : (32:ℝ) ^ (n + k) = 32 ^ k * (2 ^ n) ^ 5 := by
    rw [pow_add, mul_comm, show (32:ℝ) = 2 ^ 5 by norm_num, ← pow_mul 2 5 n, mul_comm 5 n,
      pow_mul 2 n 5]
  have hM0 : (0:ℝ) < 2 ^ n := by positivity
  rw [h32, h32]
  push_cast
  rw [pow_add (2:ℝ) n 4]
  generalize (2:ℝ) ^ n = M at hM0
  field_simp
  ring

/-- The deficit form of the mean. -/
theorem form_scale (hw : w.support ⊆ box (2 * 2 ^ n)) (hK : 0 ≤ K)
    (hs : ∀ x, |w x| ≤ K / ((2 ^ (n + 4) : ℕ) : ℝ) ^ 3) (hP : P.support ⊆ box (2 * 2 ^ n))
    (hm : mass P ≤ A) :
    |∑ a ∈ w.support, w a * ∑ b ∈ w.support, w b *
      form i j ν (slide a P) (slide a (plateau (n + 8))) (reflect (.axis 0) (plane n) (slide b P))
        (reflect (.axis 0) (plane n) (slide b (plateau (n + 8))))| ≤
      2050 ^ 6 * (K * A) ^ 2 * 1024 ^ 14 / 16 ^ 6 * (2 ^ n) ^ 4 *
        deficit i j ν (n + 8 + 6) := by
  have hA : 0 ≤ A := (mass_nonneg P).trans hm
  have hMn : 0 < 2 ^ n := by positivity
  set c := K / ((2 ^ (n + 4) : ℕ) : ℝ) ^ 3 * A with hc
  have hc0 : 0 ≤ c := by positivity
  have hb {f : Window} {r : ℕ} {u : ℝ} (hf : f.support ⊆ box r) (hr : r ≤ 2100 * 2 ^ n)
      (hu : ∀ x, |f x| ≤ u) (x : Site) : |f x| ≤ u * cube (2 ^ (n + 8 + 6)) x := by
    refine le_cube (hf.trans (box_mono (hr.trans ?_))) hu x
    rw [show n + 8 + 6 = n + 14 by omega, pow_shift]
    omega
  have h1 (x : Site) : (share w P (n + 8) x).support ⊆ box (2 * 2 ^ n + 2 * 2 ^ n) :=
    share_support hw hP
  have h2 (d x : Site) : |share w P (n + 8) d x| ≤ c :=
    (abs_share_le hs P _ d x).trans (mul_le_mul_of_nonneg_left hm (by positivity))
  have h3 {d : Site} (hd : d ∈ box (2 ^ (n + 8 + 3) + 2 * 2 ^ n)) :
      (tile (2 ^ (n + 8 - 8)) d).support ⊆ box (2 ^ n + (2 ^ (n + 8 + 3) + 2 * 2 ^ n)) := by
    simpa only [Nat.add_sub_cancel] using tile_support (r := 2 ^ (n + 8 - 8)) hd
  have h4 : 2 ^ (n + 8 + 3) = 2048 * 2 ^ n := by
    rw [show n + 8 + 3 = n + 11 by omega, pow_shift]
    norm_num
  have h0 := abs_form_resum_le (i := i) (j := j) (ν := ν) (Current.signed h).2.1 hw (.axis 0)
    (plane n) P (n + 8) fun d hd d' hd' => form_cost (s := 6) (l := n + 8) h hij hc0 zero_le_one
      hc0 zero_le_one (hb (h1 d) (by omega) (h2 d))
      (hb (h3 hd) (by omega) (abs_tile_le _ d))
      (hb (reflect_support (h1 d') (abs_plane_le n)) (by omega) (abs_reflect_le (h2 d') _ _))
      (hb (reflect_support (h3 hd') (abs_plane_le n)) (by omega)
        (abs_reflect_le (abs_tile_le _ d') _ _))
  have hd := deficit_nonneg (ν := ν) h hij (n + 8 + 6)
  refine h0.trans ?_
  have h5 : ((2 * 2 ^ (n + 8 - 8) + 1 : ℝ) ^ 3)⁻¹ * (box (2 ^ (n + 8 + 3) + 2 * 2 ^ n)).card ≤
      2050 ^ 3 := by
    rw [inv_mul_le_iff₀ (by positivity), Pressure.box_card, h4, Nat.add_sub_cancel, ← mul_pow]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    have : (0:ℝ) < 2 ^ n := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h5 2)
    (by positivity)).trans_eq ?_
  have h6 : (1024:ℝ) ^ (n + 8) = 1024 ^ 8 * (2 ^ n) ^ 10 := by
    rw [pow_add, mul_comm, show (1024:ℝ) = 2 ^ 10 by norm_num, ← pow_mul 2 10 n, mul_comm 10 n,
      pow_mul 2 n 10]
  have hM0 : (0:ℝ) < 2 ^ n := by positivity
  rw [h6, hc]
  push_cast
  rw [pow_add (2:ℝ) n 4]
  generalize (2:ℝ) ^ n = M at hM0
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
