module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Band.Limit

/-! The vacuum and the source use the same symmetric integer table.
Only the response to the change of the length is telescoped. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter Set MeasureTheory Real
open scoped Topology
open UniqueCFT.Geometry
open Loop

variable (J : ℝ → ℝ) (K : ℕ → ℕ → ℝ → ℝ)
    (η : ℝ × ℝ → ℝ) (U : ℝ → ℝ → ℝ) (τ : Band.Response)

def coarse (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  η z * (J (Ratio.radius z) + U T (z.1-z.2) + U T (z.1+z.2) -
    2 * (τ T z (12*angleWidth) - τ T z (4*angleWidth)))

def entry (T : ℝ) (n l : ℕ) (z : ℝ × ℝ) : ℝ :=
  let h := Loop.arc n
  η z * (prefixCost (fun k => K n k (Ratio.radius z)) (l-2) +
    (τ T z (2*h) - τ T z h) - (τ T z (l*h) - τ T z ((l-1:ℕ)*h)))

variable {n : ℕ}

private theorem motion (T : ℝ) (z : ℝ × ℝ) (hn : 0 < n) :
    2 * Band.motion η U τ T (2*Loop.arc n) z - Band.motion η U τ T (Loop.arc n) z =
      16 * n * η z * (τ T z (2 * Loop.arc n) - τ T z (Loop.arc n)) +
        (2 * sin z.1 * U T z.2) * fderiv ℝ η z (0,1) := by
  have h := Lattice.angle_pos hn
  have he : 16 * n * Loop.arc n = 2 * π := by
    rw [mul_assoc, Lattice.width hn, angleWidth]
    ring
  unfold Band.motion
  rw [← he]
  field_simp
  ring

theorem circle_eq (T : ℝ) (z : ℝ × ℝ) (hn : 0 < n) :
    circle (coarse J η U τ) (entry K η τ) T n z =
      vacuum J K η n z + latitude η (U T) z -
        (2 * Band.motion η U τ T (2*Loop.arc n) z - Band.motion η U τ T (Loop.arc n) z) := by
  simp only [circle, entry, coarse, vacuum, field, reading, latitude]
  rw [motion η U τ T z hn, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
    show 12*n-4*n = 8*n by omega, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
    Lattice.telescope (fun j => τ T z (j*Loop.arc n)) _ _ (by omega),
    Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat,
    mul_assoc (12:ℝ), mul_assoc (4:ℝ), Lattice.width hn]
  ring

variable {J K η U τ} {q f : ℝ}

/-- The analytic limit is taken at fixed source T, then along dyadic
mesh sizes. All changes of radius act on the same joint test. -/
theorem latitude_limit (hw : Weight η)
    (hi : ∀ᶠ m in atTop, Integrable (vacuum J K η m))
    (h₁ : Tendsto (fun m => ∫ z, vacuum J K η m z) atTop (𝓝 (2*q)))
    (he : Expansion η U f) (hv : ∀ᶠ T in atTop, Band.Variation η U τ T) :
    LatitudeLimit η (coarse J η U τ) (entry K η τ) (fun T s => q + U T s) := by
  obtain ⟨_, _, _, hd⟩ := he
  filter_upwards [hd, hv] with T hT h
  have hu := hT.2.1
  have h₂ := ((h.2.comp Band.twice).const_mul (2:ℝ)).sub (h.2.comp arc_tendsto)
  have hh := (h₁.add_const (∫ z, latitude η (U T) z)).sub h₂
  rw [mul_zero, sub_zero, sub_zero, ← Band.add_vacuum hw q hu] at hh
  have hl : Tendsto (fun n => ∫ z, circle (coarse J η U τ) (entry K η τ) T n z)
      atTop (𝓝 (∫ z, latitude η (fun s => q + U T s) z)) := by
    refine hh.congr' ?_
    filter_upwards [hi, eventually_gt_atTop 0, Band.twice.eventually h.1,
      arc_tendsto.eventually h.1] with n hg hn ha hb
    have hsum := hg.add hu
    have hdiff := (ha.const_mul (2:ℝ)).sub hb
    simp only [Pi.add_def, Pi.sub_def] at hsum hdiff
    simp only [Function.comp_apply]
    rw [← integral_add hg hu, ← integral_const_mul, ← integral_sub (ha.const_mul _) hb,
      ← integral_sub hsum hdiff]
    exact integral_congr_ae (.of_forall fun z => (circle_eq J K η U τ T z hn).symm)
  exact hl.comp (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
