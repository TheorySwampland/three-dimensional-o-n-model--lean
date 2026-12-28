module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Configuration
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Move

/-! A joint translation of the Cartesian trace can be tested
against three lowered vectors. Working on the translation ball
minus the two poles avoids paths through the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Crossing (Spectrum)
open Crossing.Mobius (point point_injective frame)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t : ℝ} {Q : FieldLaw 2} {μ : Spectrum}

open Leg (Magnetic Geometry)
variable {v w : Point 2} {U : Tensor}

open Stress.Multiple.Expansion.Window (moves connected_ball good_move)

variable {x y : Magnetic K Δ} {z : Config 2 2} {i : Fin 3}

def plain (K : Kernel 2) (Δ : ℝ) (z : Config 2 2) : Magnetic K Δ :=
  state (magneticExtension K) Δ ![0,0] z + state (magneticExtension K) Δ ![1,1] z

def shift (z : Config 2 2) (u : Point 2) : Config 2 2 := fun j => z j + u

theorem lower_vacuum (hy : Lowers i x y) : ⟪y,vacuum K Δ⟫_ℝ = 0 := by
  have he : translation emptyWord.length i = 0 := by funext j; exact Fin.elim0 j
  rw [vacuum,hy.vector,Word.P,Stress.Insertion.Radial.P,he,map_zero,inner_zero_right]

theorem lower_trace (hy : Lowers i x y) (hz : Good z) :
    ⟪x,fderiv ℝ (state (magneticExtension K) Δ ![0,0]) z (translation 2 i) +
      fderiv ℝ (state (magneticExtension K) Δ ![1,1]) z (translation 2 i)⟫_ℝ =
    ⟪y,plain K Δ z⟫_ℝ := by
  have hh (l : Fin 2 → Fin 2) := hy.vector (hz.word l)
  simp only [vector_eq_state] at hh
  rw [plain,inner_add_right,inner_add_right]
  exact congrArg₂ (· + ·) (hh ![0,0]).symm (hh ![1,1]).symm

theorem translation_derivative (h : Geometry K Δ) (hz : Good (shift z w))
    (hl : ∀ i, ∃ y, Lowers i x y ∧ ⟪y,plain K Δ (shift z w)⟫_ℝ = 0) :
    HasFDerivAt (fun u => ⟪x,plain K Δ (shift z u)⟫_ℝ) (0 : Point 2 →L[ℝ] ℝ) w := by
  let D : Point 2 →L[ℝ] Config 2 2 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have hd : HasFDerivAt (shift z) D w := D.hasFDerivAt.const_add z
  have hd' := ((state_deriv h.conformal ![0,0] hz).add
    (state_deriv h.conformal ![1,1] hz)).comp w hd
  have hh := (innerSL ℝ x).hasFDerivAt.comp w hd'
  refine hh.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
  have he : u = ∑ i, u i • axis i := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  rw [he,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨y,hy,hy'⟩ := hl i
  rw [map_smul]
  have h₀ := (lower_trace hy hz).trans hy'
  exact (congrArg (u i • ·) h₀).trans (smul_zero _)

theorem translate (h : Geometry K Δ) (hz : Good z) (hb : ∀ i, radius (z i) < 1/3)
    (hw : ‖w‖ < 1/3) (hw' : Good (shift z w))
    (hl : ∀ i, ∃ y, Lowers i x y ∧ ∀ u, ‖u‖ < 1/3 → Good (shift z u) →
      ⟪y,plain K Δ (shift z u)⟫_ℝ = 0) :
    ⟪x,plain K Δ (shift z w)⟫_ℝ = ⟪x,plain K Δ z⟫_ℝ := by
  have hf := Set.finite_range (fun i => -z i)
  have ho : IsOpen (moves z) := Metric.isOpen_ball.sdiff hf.isClosed
  have h₀ : (0 : Point 2) ∈ moves z := by
    refine ⟨Metric.mem_ball_self (by norm_num),?_⟩
    rintro ⟨i,hi⟩
    exact hz.2.1 i (neg_eq_zero.mp hi)
  have h₁ : w ∈ moves z := by
    refine ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hw,?_⟩
    rintro ⟨i,hi⟩
    exact hw'.2.1 i (by simp only [shift,← hi,add_neg_cancel])
  let F := fun u => ⟪x,plain K Δ (shift z u)⟫_ℝ
  have hd (u) (hu : u ∈ moves z) : HasFDerivAt F (0 : Point 2 →L[ℝ] ℝ) u := by
    have hg := good_move hz hb hu
    refine translation_derivative h hg ?_
    intro i
    obtain ⟨y,hy,hh⟩ := hl i
    exact ⟨y,hy,hh u (by simpa only [Metric.mem_ball,dist_zero_right] using hu.1) hg⟩
  have he := ho.is_const_of_fderiv_eq_zero (connected_ball hf)
    (show DifferentiableOn ℝ F (moves z) from
      fun u hu => (hd u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hd u hu).fderiv) h₁ h₀
  have he' : shift z 0 = z := by funext i; exact add_zero _
  unfold F at he
  rwa [he'] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole
end
