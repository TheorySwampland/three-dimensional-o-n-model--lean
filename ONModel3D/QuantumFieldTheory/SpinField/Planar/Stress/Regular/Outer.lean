module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Volume
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Shell
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Ratio.Limit

/-!
# A separated magnetic leg in a finite stress prediction

Choose a resampling radius between one sixty-fourth and one thirty-second
of the magnetic radius. The smaller prediction absorbs the stress scaling,
while the absolute moment in the punctured free cube is estimated by the
second moment of the window in the original state.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open WallGate (Cost)
open ContactGrid (window)

namespace SmallWindow

variable {C H d ζ u L : ℝ} {b : Spacing} {a : ℕ → Spacing} {R : ℕ+} {r n : ℕ}

private theorem choose_radius {P : ℕ} (hP : 0 < P) (hL : 32 * (P : ℝ) ≤ L)
    (hu : L * (b.val * (R.val : ℝ)) ≤ u) :
    ∃ r : ℕ, P * R.val ≤ r ∧ u / 64 ≤ b.val * r ∧ b.val * r ≤ u / 32 := by
  have hb : 0 < b.val := b.property
  have hR : 0 < (R.val : ℝ) := Nat.cast_pos.mpr R.pos
  have hL₀ : 0 < L := lt_of_lt_of_le (by positivity) hL
  have hu₀ := (mul_pos hL₀ (mul_pos hb hR)).trans_le hu
  have hx : (P : ℝ) * R.val ≤ u / (32 * b.val) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [hu, mul_le_mul_of_nonneg_right hL (mul_pos hb hR).le]
  let r := ⌊u / (32 * b.val)⌋₊
  have hr : P * R.val ≤ r := Nat.le_floor (by rw [Nat.cast_mul]; exact hx)
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.mul_pos hP R.pos).trans_le hr
  have hlo : u / (32 * b.val) < (r : ℝ) + 1 := Nat.lt_floor_add_one _
  have hhi : (r : ℝ) ≤ u / (32 * b.val) := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ (by positivity)] at hlo
  rw [le_div_iff₀ (by positivity)] at hhi
  exact ⟨r, hr, by linarith only [hlo, mul_le_mul_of_nonneg_left hr' hb.le],
    by linarith only [hhi]⟩

private theorem annulus_geometry {Y : Finset Site} {g : Site → ℝ}
    (hu : b.val ≤ u) (hr : b.val * r ≤ u / 32)
    (hn : ⌈4 * u / b.val⌉₊ ≤ n) (hY : Y ⊆ box ⌈2 * u / b.val⌉₊)
    (hg : ∀ y ∈ Y, g y ≠ 0 → u / 4 < b.val * ‖y‖) :
    8 * r ≤ 4 * n ∧ (∀ y ∈ Y, b.val * ‖y - 0‖ ≤ 3 * u) ∧
    (∀ y ∈ Y, g y ≠ 0 → y ∈ box (4*n) \ box (8*r)) := by
  have hu₀ := b.property.trans_le hu
  have h₁ : 4 * u ≤ (n : ℝ) * b.val :=
    (div_le_iff₀ b.property).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn))
  have h₂ : ⌈2 * u / b.val⌉₊ ≤ 4 * n := by
    rw [Nat.ceil_le, Nat.cast_mul, Nat.cast_ofNat, div_le_iff₀ b.property]
    linarith only [h₁, hu₀]
  refine ⟨?_, ?_, ?_⟩
  · have ht : (8 * (r : ℝ)) * b.val ≤ (4 * (n : ℝ)) * b.val := by
      linarith only [hr, h₁, hu₀]
    exact_mod_cast (mul_le_mul_iff_left₀ b.property).mp ht
  · intro y hy
    have h₃ := Nat.ceil_lt_add_one (show 0 ≤ 2 * u / b.val from
      div_nonneg (mul_nonneg zero_le_two hu₀.le) b.property.le)
    rw [sub_zero]
    have hh := mul_le_mul_of_nonneg_left ((mem_box_norm.mp (hY hy)).trans h₃.le) b.property.le
    rw [mul_add, mul_div_cancel₀ _ b.property.ne'] at hh
    linarith only [hh, hu]
  · intro y hy hgy
    refine Finset.mem_sdiff.mpr ⟨Cut.box_subset h₂ (hY hy), ?_⟩
    intro hx
    have hm : ‖y‖ ≤ 8 * (r : ℝ) := by exact_mod_cast mem_box_norm.mp hx
    linarith only [mul_le_mul_of_nonneg_left hm b.property.le, hg y hy hgy, hr]

private theorem outer_scale {t E V : ℝ} (ht : 0 < u) (hs : u / 64 ≤ t)
    (hζ : 0 < ζ) (hv : 0 < V) (hC : 0 < C) (hH : 0 < H) (hE : 0 < E) :
    u ^ (d + ζ) * (C * H * (E * t ^ (-3 - ζ)) * (V * u ^ (3 - d))) ≤
      C * H * E * V * (1 / 64 : ℝ) ^ (-3 - ζ) := by
  have hx := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < u / 64) hs
    (by linarith : -3 - ζ ≤ 0)
  rw [div_eq_mul_one_div u 64, Real.mul_rpow ht.le (by norm_num)] at hx
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx hE.le) (mul_pos hC hH).le) (by positivity))
    (by positivity : 0 ≤ u ^ (d + ζ))).trans_eq ?_
  have he : u ^ (d + ζ) * u ^ (-3 - ζ) * u ^ (3 - d) = 1 := by
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, show d + ζ + (-3 - ζ) + (3 - d) = 0 by ring,
      Real.rpow_zero]
  calc
    _ = C * H * E * V * (1 / 64 : ℝ) ^ (-3 - ζ) *
      (u ^ (d + ζ) * u ^ (-3 - ζ) * u ^ (3 - d)) := by ring
    _ = _ := by rw [he, mul_one]

/-- The prediction radius can be arbitrarily larger than the shell.
The threshold for separating the window from the stencil is independent
of the sequence of widths. -/
theorem readPart_window_prediction_outer (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hD : Calibrated ν Δ B z D) {ε F G : ℝ} {c : Part} (hε : 0 < ε)
    (hf : FiniteComparison ν Δ c ε F) (hs : TemplateStart ν Δ B z c ε G)
    (hc : ∃ C : ℝ, 0 < C ∧ ∀ᶠ r : ℕ in atTop,
      Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (he : ∃ H : ℝ, 0 < H ∧ ∀ᶠ r : ℕ in atTop, ∀ m : ℕ, 8*r ≤ m →
      Cost betaChi (box m \ box (4*r)) (box m \ box (8*r)) (cubeWall (4*r+1)) H)
    (ha : Vanishing a) (hd : Δ < d) (hd' : d < 1) (hζ : 0 < ζ)
    {T : Tensor} (hT : T.IsSymm) :
    ∀ᶠ L : ℝ in atTop, ∃ J : ℝ, 0 < J ∧ ∀ᶠ k in atTop, ∀ w : Width, ∀ u : ℝ, ∀ n : ℕ,
      ∀ i : Fin 2, ∀ Y ⊆ box ⌈2 * u / (a k).val⌉₊, ∀ g : Site → ℝ,
      (∀ y ∈ Y, |g y| ≤ 1) → (∀ y ∈ Y, g y ≠ 0 → u / 4 < (a k).val * ‖y‖) →
      L * ((a k).val * ((widthRadius D k c w).val : ℝ)) ≤ u →
      u ≤ 1 → ⌈4 * u / (a k).val⌉₊ ≤ n →
      prediction (u ^ (d + ζ) •
        (readPart Δ B z D (a k) k T c w * window z (a k) i Y g)) n ≤ J := by
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨H, hH, he⟩ := he
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (hc.and he))
  obtain ⟨P, hP, E, hE, hp⟩ := hD.prediction_part_shell hε hf hs ha hT hζ one_pos
  obtain ⟨V, hV, hv⟩ := small_window_bound hν hS h 1 hd hd' (by norm_num : (0 : ℝ) < 3)
  let Q := max P N
  have hQ : 0 < Q := hP.trans_le (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (32 * (Q : ℝ))] with L hL
  refine ⟨C * H * E * Real.sqrt V * (1 / 64 : ℝ) ^ (-3 - ζ), by positivity, ?_⟩
  filter_upwards [hp, (Ratio.tendsto_atBot_of_vanishing ha).eventually hv]
    with k hk hvar w u n i Y hY g hg hy hu hu' hn
  let R := widthRadius D k c w
  obtain ⟨r, hr, hlo, hhi⟩ := choose_radius hQ hL hu
  have hrP := (Nat.mul_le_mul_right R.val (le_max_left P N)).trans hr
  have hrR := (Nat.le_mul_of_pos_left R.val hP).trans hrP
  have hrN := (le_max_right P N).trans ((Nat.le_mul_of_pos_right Q R.pos).trans hr)
  obtain ⟨hr₀, hc', he'⟩ := hN r hrN
  have h₁ : (a k).val ≤ u := by
    have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr₀
    linarith only [le_mul_of_one_le_right (a k).property.le hr', hhi,
      (show 0 < (a k).val from (a k).property)]
  have hu₀ := (a k).property.trans_le h₁
  obtain ⟨hn', hbox, hout⟩ := annulus_geometry h₁ hhi hn hY hy
  have hx := IsBoundedObservable.of_continuous (readPart_continuous Δ B z D (a k) k T c w)
  have hx' := dependsOn_box_mono hrR (readPart_dependsOn Δ B z D (a k) k T c w)
  have hb := window_exterior_prediction hν hr₀ hn' hC hH hc' (he' _ hn') hx hx' hout z (a k) i
  have ht := hk w r hrP (hhi.trans (by linarith only [hu']))
  have hh := hvar u 0 Y (fun y => |g y|) 0 h₁ hu'
    (fun y hmem => (abs_abs _).trans_le (hg y hmem)) hbox
  simp only [mul_one, sq_abs] at hh
  have hh' := Real.sqrt_le_sqrt hh
  rw [Real.sqrt_mul hV.le, Real.sqrt_sq (Real.rpow_nonneg hu₀.le _)] at hh'
  rw [prediction_smul, abs_of_pos (Real.rpow_pos_of_pos hu₀ _)]
  refine (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left ht (mul_pos hC hH).le) hh' (Real.sqrt_nonneg _)
    (mul_nonneg (mul_pos hC hH).le ((prediction_nonneg _ _).trans ht))))
    (Real.rpow_nonneg hu₀.le _)).trans ?_
  exact outer_scale hu₀ hlo hζ (Real.sqrt_pos.mpr hV) hC hH hE

end SmallWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
