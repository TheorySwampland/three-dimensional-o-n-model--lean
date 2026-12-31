module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Absolute

/-! Choose the correlation tolerance from the desired moment and rate before restricting the law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Heat

open Letter.Packet
open Letter.Packet.Field.Annulus (Local Prediction Track within beyond band fraction shrink shrink_eq shrink_small
  fraction_unit double double_small shrink_double pair_ae)
open Stress.Insertion.Radial (Band UnitRadius flow flow_one flow_mul flow_symm band_invariant)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Letter.Packet.Field

variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}

private theorem absorb {a b e C X Y H R : ℝ} (ha : 0 < a)
    (he : 2 * b * e ≤ min a 1) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hr : H^2 ≤ R) (h : Y ≤ b * (e * Real.sqrt Y * Real.sqrt X + C * H * Real.sqrt X)) :
    Y ≤ 2*a * X + ((b*C)^2 / a) * R := by
  have hxy : Real.sqrt Y * Real.sqrt X ≤ X + Y := by
    linarith only [sq_nonneg (Real.sqrt Y - Real.sqrt X),Real.sq_sqrt hx,Real.sq_sqrt hy,hx,hy]
  have hm : 2*b*e * (Real.sqrt Y * Real.sqrt X) ≤ a*X + Y := by
    have hi := mul_le_mul_of_nonneg_left hxy (le_min ha.le zero_le_one)
    linarith only [hi,mul_le_mul_of_nonneg_right he
      (show 0 ≤ Real.sqrt Y * Real.sqrt X by positivity),
      mul_le_mul_of_nonneg_right (min_le_left a 1) hx,
      mul_le_mul_of_nonneg_right (min_le_right a 1) hy]
  have hh : 2 * (b*C*H*Real.sqrt X) ≤ a*X + ((b*C)^2/a)*R := by
    rw [div_mul_eq_mul_div,← sub_le_iff_le_add',le_div_iff₀ ha]
    have ht := sq_nonneg (a * Real.sqrt X - b*C*H)
    rw [sub_sq,mul_pow,Real.sq_sqrt hx] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hr (sq_nonneg (b*C))]
  linarith only [h,hm,hh]

def tolerance (p : ℕ) (τ : ℝ) : ℝ := min (τ^p / 2) 1 / (2 * 2^p)

def cost (p : ℕ) (τ C : ℝ) : ℝ := (2^p*C)^2 / (τ^p/2)

theorem order (s : Data Q K Δ) (hg : Reference.Generates G Q)
    {τ C : ℝ} {p : ℕ} (hp : 3 ≤ p) (hτ : 0 < τ)
    (h : Gap s (double m) (tolerance p τ) C)
    (hX : Local (shrink R m) X) (hY : Prediction Q R X Y) :
    let μ := Q.toMeasure
    lpNorm Y p μ ^ p ≤ τ^p * lpNorm X p μ ^ p + cost p τ C * lpNorm Y ↑(p-1:ℕ) μ ^ p := by
  intro μ
  let ε := tolerance p τ
  have hx := hX.mem Q (↑p)
  have hy := hY.local.mem Q (↑p)
  have hh := hY.power hX (by omega : 2 ≤ p)
  have h := (Annulus.young hp hx hy hh).trans (mul_le_mul_of_nonneg_left (absolute s hg (shrink_double R m) h (by omega : 0 < p)
    X Y hX.inside hY.annular hx hy)
    (by positivity))
  have hp' : 2 ≤ p := by omega
  have h₀ : MemLp (fun ω => |Y ω|) (↑(p-1:ℕ)) μ :=
    hy.norm.mono_exponent (Nat.cast_le.mpr (Nat.sub_le _ _))
  have hr := Color.half_moment hp' (fun ω => abs_nonneg (Y ω)) h₀
  rw [lpNorm_fun_abs hy.aestronglyMeasurable] at hr
  rw [Color.moment_eq (by omega : 0 < p) (fun ω => abs_nonneg (Y ω))
    hy.aestronglyMeasurable.norm,lpNorm_fun_abs hy.aestronglyMeasurable] at h
  have he' : 2 * 2^p * ε ≤ min (τ^p/2) 1 :=
    (mul_div_cancel₀ _ (by positivity : 2 * (2:ℝ)^p ≠ 0)).le
  simpa only [cost,μ,mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0)] using absorb (by positivity) he'
    (pow_nonneg lpNorm_nonneg _) (pow_nonneg lpNorm_nonneg _) hr h

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
