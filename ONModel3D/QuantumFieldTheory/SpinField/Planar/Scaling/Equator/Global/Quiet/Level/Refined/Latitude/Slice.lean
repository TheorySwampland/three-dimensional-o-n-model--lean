module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Latitude.Mean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Slope.Layer
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The tube increment at one latitude, averaged over the cap radius.
The disk and both comparison profiles are read in the same chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude

open Filter Metric Real Set
open Loop (patch)
open UniqueCFT.Entropy.Sweep (magnify)
open UniqueCFT.Entropy.Sweep.ArcLoop (orbit_re orbit_im orbit_norm)
open scoped Topology ComplexConjugate

variable {θ r s t h ε : ℝ} {z w : ℂ}

open Corner.Shape (angle radius)
open UniqueCFT.Entropy.Sweep (direction norm_mul_direction)

variable {q : ℝ}

open Corner (Rotations Polar)
open Corner.Shape (outer)
open Corner.Mix (Admissible)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Modular.Inclusion (Ground)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ξ : ℝ → H} {T c : ℝ} {η : ℝ → ℝ}

open Corner.Average (OrderedLayer Window avg)
open MeasureTheory
open UniqueCFT.Entropy.Sweep (orientation)

variable {K B : ℝ} {f : C(Circle, ℝ)}

def base (G : Ground H) (x : H) := Corner.Shape.value G x (1/4) 1

def response (G : Ground H) (x : H) (θ : ℝ) (η : ℝ → ℝ) (h : ℝ) : ℝ :=
  h⁻¹ * ∫ r, η r * (tubeCost G x θ r h - base G x r 0)

def size (G : Ground H) (x : H) : ℝ :=
  Corner.Mix.reading (outer G 1) x G.vacuum

theorem ordered (p : Polar G x) : OrderedLayer (base G x) (size G x) :=
  local_room.ordered p.vacuum (p.finite _ (Corner.Shape.radius_pos
    ⟨one_pos,by linarith only [pi_gt_three]⟩))

theorem integral_tube (p : Polar G x) (ht : θ ∈ belt) (h : ℝ)
    (hη : Continuous η) (hs : tsupport η ⊆ widths) :
    Integrable fun r => η r * tubeCost G x θ r h := by
  have hc : IsCompact (tsupport η) := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport η) ((show tsupport η ⊆ Ioo _ _ from hs).trans Ioo_subset_Icc_self)
  have hi : IntegrableOn (fun r => tubeCost G x θ r h) (tsupport η) :=
    ((tubeCost_mono p ht h).mono hs).integrableOn_isCompact hc
  refine (hi.continuousOn_mul hη.continuousOn hc).integrable_of_forall_notMem_eq_zero fun r hr => ?_
  rw [image_eq_zero_of_notMem_tsupport hr,zero_mul]

theorem integral_response (p : Polar G x) (ht : θ ∈ belt) (h : ℝ)
    (hη : Continuous η) (hs : tsupport η ⊆ widths) :
    Integrable fun r => η r * (tubeCost G x θ r h - base G x r 0) := by
  have hc : HasCompactSupport η := isCompact_Icc.of_isClosed_subset
    (isClosed_tsupport η) ((show tsupport η ⊆ Ioo _ _ from hs).trans Ioo_subset_Icc_self)
  simp only [mul_sub]
  exact (integral_tube p ht h hη hs).sub
    (Corner.Average.integrable hη hc ((ordered p).rising _).mono)

theorem Short.slice (l : Short ε h) (p : Polar G (ξ T)) (hg : Rotations G ξ)
    (ht : θ ∈ belt) (w : Window η (49/100) (52/100) K) :
    variation (base G (ξ T)) η h (bump θ + ContinuousMap.const Circle (-ε)) ≤
        response G (ξ T) θ η h ∧
    response G (ξ T) θ η h ≤
      variation (base G (ξ T)) η h (bump θ + ContinuousMap.const Circle ε) := by
  have hi := integral_response p ht h w.continuous w.support
  have hj (f : C(Circle, ℝ)) : Integrable fun r => η r *
      (base G (ξ T) r (h • f) - base G (ξ T) r 0) := by
    simp only [mul_sub]
    exact (w.integrable ((ordered p).rising _).mono).sub (w.integrable ((ordered p).rising _).mono)
  unfold variation response
  refine ⟨mul_le_mul_of_nonneg_left (integral_mono (hj _) hi ?_) (inv_nonneg.mpr l.length.le),
    mul_le_mul_of_nonneg_left (integral_mono hi (hj _) ?_) (inv_nonneg.mpr l.length.le)⟩
  · intro r
    by_cases hr : r ∈ tsupport η
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (l.compare p hg ht (w.support hr)).1 _)
        (w.nonneg r)
    · simp [image_eq_zero_of_notMem_tsupport hr]
  · intro r
    by_cases hr : r ∈ tsupport η
    · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (l.compare p hg ht (w.support hr)).2 _)
        (w.nonneg r)
    · simp [image_eq_zero_of_notMem_tsupport hr]

theorem sliced_profile (p : Polar G x) (hη : ContDiff ℝ 1 η) (hs : tsupport η ⊆ widths)
    (f : C(Circle, ℝ)) :
    Tendsto (fun h => variation (base G x) η h f) (𝓝[>] (0:ℝ))
      (𝓝 ((-∫ r, deriv η r * Corner.disk G x r) * ∫ z, f z ∂orientation)) := by
  have hv := p.variation_limit (49/100) (52/100) (by norm_num) (by norm_num)
    (by linarith only [pi_gt_three]) η hη hs orientation f
  exact hv.congr' (Corner.variation_value G p.unit local_room hs f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Latitude
