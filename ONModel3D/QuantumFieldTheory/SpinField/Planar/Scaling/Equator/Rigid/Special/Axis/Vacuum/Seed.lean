module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Spectral
import UniqueCFT.Geometry.Cone.Cut

/-! A local vector has finite logarithmic moment on the first
parabolic cut. An outer wedge supplies the upper bound and
its real Tomita graph supplies the lower bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum

open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Modular.Logarithm
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector Filter MeasureTheory Set
open UniqueCFT.Geometry.Cone (vertical)
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {M : VonNeumannAlgebra E} {Ω x : E}
    {V W : ClosedSubmodule ℝ E} {T s : ℝ}

theorem sampled_of_finite (h : StandardAt M Ω) (hf : FiniteForm (localSpace M Ω) x) :
    Bounded (sample Ω M) x := by
  have hlog := (entropy_integral (standard h.1 h.2) x
    ((finiteForm_standard (standard h.1 h.2) x).mp hf)).1
  exact (sampled h x).mp (hlog.div_const (2 * π))

omit [CompleteSpace E] in
theorem finite_of_local (hx : x ∈ V) (hw : FiniteForm W x) (h : V ≤ W) : FiniteForm V x := by
  have hc : ContinuousOn (resolvent V x) (Ioi 0) := by
    apply (Projection.Axis.continuousOn_value V x).sub
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      (fun _ hs => (add_pos one_pos (mem_Ioi.mp hs)).ne')
  refine hw.mono' (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_of_nonneg (resolvent_nonneg hx ht)]
  exact resolvent_le h x ht

theorem seed (K : Kinematics G) (H : Shift G) (hT : 0 < T)
    (hx : x ∈ network G (cone (vertical T)))
    (hw : FiniteForm (network G (wedge s 0 0)) x) (ht : T ≤ s) :
    FiniteForm (localSpace (side K H s s⁻¹) G.vacuum) x := by
  have hs := hT.trans_le ht
  have he : const s⁻¹ ≤ vertical T := by
    intro y
    change s⁻¹ ≤ (1 + y^2) / T
    rw [← one_div]
    exact (div_le_div_of_nonneg_left zero_le_one hT ht).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) hT.le)
  refine finite_of_local ?_ hw ?_
  · rw [constant_side K H hs]
    exact mono G (cone_anti he) hx
  · unfold network
    rw [← side_zero K H s]
    exact localSpace_mono (side_anti K H s (inv_pos.mpr hs).le) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum
