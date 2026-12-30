module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Convolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Time
import Mathlib.Tactic.Ring

/-! For a fixed insertion, integrate the distribution against the
probe position. The two terms see exactly the same displacement,
so the difference is retained after Fubini. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open Motion
open scoped Topology

open Insertion (loss regularPart)
open Equator.Quiet.Sphere renaming weight → density

variable {K : Kernel} {m : Point 2 → ℝ} {F : PairField} {d T ε C n h : ℝ}
    {f : Point 2 → ℝ}

namespace Representation

variable (r : Representation F d T ε C K m) (B : ProbeBound n h)

include r B

theorem integrable_pair (z : Point 2) (hf : Integrable f)
    (hw : ∀ p, Cap.window n p = 0 → f p = 0) :
    Integrable (fun v : Point 2 × Point 2 =>
      f v.1 * regularPart ε (probe h v.1) z (K z) v.2) (volume.prod volume) := by
  have hm : Measurable (fun v : Point 2 × Point 2 => ((v.1, z), v.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  have he := (regular_measurable r.measured ε h).comp hm
  refine (hf.norm.mul_prod ((probeCost_integrable z).const_mul
    (density 3 z * C * loss ε * B.B))).mono'
      (hf.aestronglyMeasurable.comp_fst.mul he.aestronglyMeasurable) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (r.probe_bound B z)] with v hv
  rw [norm_mul, Real.norm_eq_abs (regularPart _ _ _ _ _)]
  by_cases h₀ : Cap.window n v.1 = 0
  · rw [hw _ h₀, norm_zero, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (hv _ h₀) (norm_nonneg _)

theorem simultaneous (z : Point 2) (hf : Integrable f) (hh : 0 < h)
    (hw : ∀ p, Cap.window n p = 0 → f p = 0) :
    (∫ p, f p * tested K m ε h p z) =
      (∫ t, f (z - h • t) * m z ∂sensor) +
        ∫ q, ∫ t, regularPart ε (fun y => f (y - h • t)) z (K z) q ∂sensor := by
  have hi := r.integrable_pair B z hf hw
  have ht (p : Point 2) : f p * tested K m ε h p z =
      (f p * probe h p z) * m z + ∫ q, f p * regularPart ε (probe h p) z (K z) q := by
    rw [tested, mul_add, ← mul_assoc, integral_const_mul]
  simp only [ht]
  rw [integral_add ((probe_integrable hf hh z).mul_const (m z)) hi.integral_prod_left,
    integral_mul_const, integral_mul_const, integral_probe hh, ← integral_prod _ hi,
    integral_prod_symm _ hi]
  exact congrArg (_ + ·) (integral_congr_ae (.of_forall fun q => convolve_part hf hh ε z q (K z)))

theorem probe_speed (z : Point 2) (hh : 0 < h) {u : ℝ}
    (hi : Integrable (fun p => speedTest n 0 p z u)) :
    (∫ p, speedTest n 0 p z u * tested K m ε h p z) =
      (∫ t, massAt m n 0 Prod.snd (shiftBy h) ((t,u),z) ∂sensor) +
        ∫ q, ∫ t, partAt K ε n 0 Prod.snd (shiftBy h) (((t,u),q),z) ∂sensor := by
  have hw (p : Point 2) (hp : Cap.window n p = 0) :
      speedTest n 0 p z u = 0 := by rw [speedTest, hp, zero_mul]
  simpa only [massAt, partAt, regularPart, speedShift, shiftBy, sub_eq_add_neg] using
    r.simultaneous B z hi hh hw

end Representation


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Diagonal
end
