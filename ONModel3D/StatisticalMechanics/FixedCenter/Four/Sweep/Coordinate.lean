module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Transfer

/-! Weighted prediction errors for the strong coordinate and the outer
coordinate, and the unconditional outer second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology
open Compare (continuous_coordinate abs_coordinate_le)

variable {N : ℕ+} {a b c : Fin N} {R k : ℕ} {β u s h v B : ℝ}
  {P : Plan (DyadicTorus k) R} {j : Fin R}
  {hab : a ≠ b} {w : Table (DyadicTorus k) R N} {f : Spin N → ℝ}

local notation "T" => DyadicTorus k
local notation "H" => dyadicAction β a b k s h

theorem axis_eq (hab : a ≠ b) (P : Plan T R) (j : Fin R)
    (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    x hab H P j i ω σ - level β a b k s h =
    deviation hab H P j Sum.inr (fun y => y.val a) i ω σ := by
  have he := Compare.mean_pendant_site β (dyadicProjection k) s h a b i (fun y => y.val a)
  exact congrArg (x hab H P j i ω σ - ·) he.symm

theorem outside_eq (hab : a ≠ b) (hca : c ≠ a) (P : Plan T R) (j : Fin R)
    (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    deviation hab H P j Sum.inr (fun y => y.val c) i ω σ =
    prediction hab H P j Sum.inr (fun y => y.val c) i ω σ := by
  have he : mean H (fun τ => (τ (.inr i)).val c) = 0 :=
    Compare.mean_pendant_zero (dyadicProjection k) b hca (.inr i)
  rw [deviation, he, sub_zero]

theorem Input.first (hi : Input hab H P j B) (hB : 0 ≤ B)
    (p : Pressure.Window β a b k u s h) (hP : P.Valid)
    (hw : Weight hab H P j w) (he : w ≤ entrance hab H P j) :
    avg H P (fun i ω σ => w i ω σ * (x hab H P j i ω σ - level β a b k s h) ^ 2) ≤
      payment N s h B * Real.sqrt (avg H P w) := by
  simp_rw [axis_eq]
  exact transfer_entry p hP hw he (continuous_coordinate a) (fun y => abs_coordinate_le y a)
    (hi.coordinate_le hB hw a)

theorem Input.outside (hi : Input hab H P j B) (hB : 0 ≤ B)
    (p : Pressure.Window β a b k u s h) (hP : P.Valid) (hca : c ≠ a)
    (hw : Weight hab H P j w) (he : w ≤ entrance hab H P j) :
    avg H P (fun i ω σ =>
      w i ω σ * prediction hab H P j Sum.inr (fun y => y.val c) i ω σ ^ 2) ≤
      payment N s h B * Real.sqrt (avg H P w) := by
  simp_rw [← outside_eq hab hca]
  exact transfer_entry p hP hw he (continuous_coordinate c) (fun y => abs_coordinate_le y c)
    (hi.coordinate_le hB hw c)

theorem prediction_sq_le (hab : a ≠ b) (β s h : ℝ) (P : Plan T R) (j : Fin R) (c : Fin N)
    (i : T) (ω : Tape T R) (σ : Vertex T → Spin N) :
    prediction hab (dyadicAction β a b k s h) P j Sum.inr (fun y => y.val c) i ω σ ^ 2 ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mpr
  unfold prediction
  exact Record.abs_look_le hab (Variance.continuous_dyadic β a b k s h)
    (Variance.continuous_coordinate (.inr i : Vertex T) c)
    (Variance.abs_coordinate_le (.inr i : Vertex T) c) σ

theorem Input.all_outside (hi : Input hab H P j B) (hB : 0 ≤ B)
    (p : Pressure.Window β a b k u s h) (hP : P.Valid) (hca : c ≠ a)
    (hv : intensity hab H P j ≤ v) :
    avg H P (fun i ω σ => prediction hab H P j Sum.inr (fun y => y.val c) i ω σ ^ 2) ≤
      payment N s h B + v := by
  have hH := Variance.continuous_dyadic β a b k s h
  have hw := unit_weight hab H P j
  have ht := transfer_extra p hP hw (continuous_coordinate c) (fun y => abs_coordinate_le y c)
    (hi.coordinate_le hB hw c) (tame_cover hab H P j hH) (cover_nonneg hab H P j)
  have hr (i : T) (ω : Tape T R) (σ : Vertex T → Spin N)
      (hi : Sum.inr i ∈ pre hab H P ω (P.atSite j i) σ) :
      1 * deviation hab H P j Sum.inr (fun y => y.val c) i ω σ ^ 2 ≤ cover hab H P j i ω σ := by
    rw [one_mul, outside_eq hab hca]
    exact (prediction_sq_le hab β s h P j c i ω σ).trans (one_le_cover hab H P j hi)
  specialize ht hr
  simp only [outside_eq hab hca, one_mul, avg_const P hH, Real.sqrt_one, mul_one] at ht
  exact ht.trans (add_le_add_right ((avg_cover_le hab H P j hH hP).trans hv) _)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
