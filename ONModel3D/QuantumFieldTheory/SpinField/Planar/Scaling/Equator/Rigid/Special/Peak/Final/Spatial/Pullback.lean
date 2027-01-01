module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Spatial.Interchange
import Mathlib.Tactic.FieldSimp

/-! Pull back the two absolute integrability statements to
the common integration variable of the mixed response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion
open Source.Lattice (Window direction outer)
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Spatial

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

variable {A n : ℝ}

theorem pullback (t : ℝ) (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1)
    {f : Point 2 → ℝ} (hf : Integrable f) :
    Integrable (fun x => jacobian t s x u * f (moving t s x u)) := by
  have he := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
    (volume : Measure (Point 2)) MeasurableSet.univ
    (fun x _ => (moving_differentiable t hs.le hu.1 x).hasFDerivAt.hasFDerivWithinAt)
    (moving_injective t hs.le hu).injOn f
  simp only [image_univ,(moving_surjective t hs.le hu).range_eq,integrableOn_univ,
    smul_eq_mul,abs_det_moving t hs.le hu] at he
  exact he.mp hf

theorem row_integrable (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1)
    (hn : 0 ≤ n) (hd : h ≤ exp (-n)) (ha : ready F w A n t s h u) :
    Integrable (fun x => outer t s n x u * row F w t s h x u) := by
  have hh : h ∈ Ioc (0:ℝ) (1/100) := ⟨Approx.Data.positive ha,Approx.Data.tiny ha⟩
  refine (pullback t hs hu (Approx.Data.integrable_sample ha).integral_prod_left).congr
    (.of_forall fun x => ?_)
  simp only [row,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z => sample_eq F w t hs hu hn hh hd x z)

theorem diagonal_integrable (hs : 0 < s) (hu : u ∈ Icc (0:ℝ) 1)
    (ha : ready F w A n t s h u) :
    Integrable (fun x => density n t s x u * response F w t s x u (moving t s x u)) := by
  refine (pullback t hs hu (Approx.Data.diagonal ha)).congr (.of_forall fun x => ?_)
  have hj := jacobian_pos t hs.le x hu
  simp only [body,original_moving t hs.le hu]
  field_simp

end Spatial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
