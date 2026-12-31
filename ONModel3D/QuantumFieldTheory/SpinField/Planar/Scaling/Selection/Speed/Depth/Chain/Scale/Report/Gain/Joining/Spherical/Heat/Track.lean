module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Heat.Bound

/-! Annular scaling multiplies the radius ratios before estimating the final prediction. -/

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


variable {G : Reference.Source} {r R t : Spacing} {α : ℝ}
    {X Y : Field 2 → ℝ} {m : ℕ}
    {Z : ℕ → Field 2 → ℝ}

theorem track (h : Letter.Packet.Field.Annulus.Track Q Δ R m Z) (s : Data Q K Δ) (hg : Reference.Generates G Q)
    (hs : Recovery.Separation.Conditional Q
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val)) (n : ℕ) :
    read s hg (h.local n) = flow (magneticExtension K) Δ
      ((fraction m).val ^ n) (read s hg h.first) := by
  have ht := fraction_unit h.wide
  induction n with
  | zero => rw [pow_zero,flow_one s.conformal s.bounded]
  | succ n ih =>
    have hr := (shrink_small R h.wide).trans (half_le_self R.property.le)
    have h₁ := predict s hg hs (h.next n) ((h.scaled n).enlarge hr)
    have h₂ : read s hg (h.scaled n) = read s hg (h.local n) :=
      read_scale s hg (h.local n) m (shrink_eq R m)
    rw [enlarge s hg (h.scaled n) (R := R) (t := fraction m) rfl ht.2,h₂,ih,
      flow_mul s.conformal s.bounded ht (Multiple.Expansion.unit_pow ht n)] at h₁
    rw [pow_succ']
    exact h₁

variable {s : Data Q K Δ} {hg : Reference.Generates G Q}

theorem second (h : Letter.Packet.Field.Annulus.Track Q Δ R m Z)
    (hs : Recovery.Separation.Conditional Q
      (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (ha : 0 ≤ α) (hf : Fades s hg h.first α) (n : ℕ) :
    lpNorm (Z n) 2 Q.toMeasure ≤
      (2:ℝ)^α * (((fraction m).val^α)^n * lpNorm (Z 0) 2 Q.toMeasure) := by
  cases n with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_mul_of_one_le_left lpNorm_nonneg (Real.one_le_rpow (by norm_num) ha)
  | succ n =>
    have ht : UnitRadius (double m).val := ⟨(double m).property,(double_small h.wide).le⟩
    have hp := Multiple.Expansion.unit_pow (fraction_unit h.wide) n
    have h₂ : read s hg (h.scaled n) = read s hg (h.local n) :=
      read_scale s hg (h.local n) m (shrink_eq R m)
    refine (flow_bound (h.next n) (h.scaled n) s hg (shrink_double R m) ht.2).trans ?_
    rw [h₂,track h s hg hs,flow_mul s.conformal s.bounded ht hp]
    refine (hf _ (ht.mul hp)).trans_eq ?_
    have he : (double m).val * (fraction m).val ^ n = 2 * (fraction m).val ^ (n+1) := by
      rw [pow_succ',← mul_assoc]
      rfl
    rw [he,Real.mul_rpow (by norm_num) (pow_nonneg (fraction m).property.le _),
      ← Real.rpow_natCast_mul (fraction m).property.le,mul_comm ((n+1:ℕ):ℝ) α,
      Real.rpow_mul_natCast (fraction m).property.le,mul_assoc]

end Heat

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
