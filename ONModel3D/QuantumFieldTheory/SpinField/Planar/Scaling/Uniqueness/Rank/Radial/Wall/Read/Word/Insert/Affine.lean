module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Insert.Energy
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Move

/-! When d is below three the translation derivative already lies below
the first dipole energy plus one. Hence the two-leg reading is affine
in its center, even when the original energy is above that threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial hiding step
open Thermal.Infrared
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Dipole (vacuum base)
open Thermal.Dose.Neutral.Fourier (Label)
open NonGaussian.Pairing (WordBound)
open Thermal.Crossing (Spectrum)
open Stress.Fusion.Odd (Full)
open Channel (ground)
open Wedge
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {μ : Spectrum} {K : Kernel 2} {Δ d e J p : ℝ}
  {x y : Magnetic K Δ} {t : ℕ → ℝ} {u : ℕ → Magnetic K Δ} {h : Geometry K Δ}

open Thermal.Dose.Neutral
open Thermal.Dose.Neutral.Dipole (plain shift lower_trace)
open Thermal.Dose.Neutral.Fourier (cosine charge)
open Stress.Multiple.Expansion.Window (moves connected_ball good_move)
variable {v w : Point 2} {z : Config 2 2}

private def slopeMap (K : Kernel 2) (Δ : ℝ) (z : Config 2 2)
    (y : Fin 3 → Magnetic K Δ) : Point 2 →L[ℝ] ℝ :=
  ∑ i, ⟪y i,plain K Δ z⟫_ℝ • ContinuousLinearMap.proj (R := ℝ) i

private theorem constant_derivative (h : Geometry K Δ)
    (hz : Good (shift z w)) {y : Fin 3 → Magnetic K Δ}
    (hl : ∀ i, Lowers i x (y i))
    (ht : ∀ i, ⟪y i,plain K Δ (shift z w)⟫_ℝ = ⟪y i,plain K Δ z⟫_ℝ) :
    HasFDerivAt (fun u => ⟪x,plain K Δ (shift z u)⟫_ℝ) (slopeMap K Δ z y) w := by
  let D : Point 2 →L[ℝ] Config 2 2 := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have hd : HasFDerivAt (shift z) D w := D.hasFDerivAt.const_add z
  have hd' := ((state_deriv h.conformal ![0,0] hz).add
    (state_deriv h.conformal ![1,1] hz)).comp w hd
  refine ((innerSL ℝ x).hasFDerivAt.comp w hd').congr_fderiv
    (ContinuousLinearMap.ext fun u => ?_)
  have he : u = ∑ i, u i • axis i := by
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  conv_lhs => rw [he,map_sum]
  rw [slopeMap,sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact (congrArg (u i • ·) ((lower_trace (hl i) hz).trans (ht i))).trans (mul_comm ..)

theorem affine (h : Geometry K Δ) (hf : Channel.Floor K Δ e)
    (he : 1 ≤ e) (hd : d < 3) (hx : x ∈ Band (magneticExtension K) Δ d)
    (hv : v ≠ 0) (hr : radius v < 1/3) :
    let z := (![v,-v] : Config 2 2)
    ∃ L : Point 2 →L[ℝ] ℝ, ∀ w, ‖w‖ < 1/3 → Good (shift z w) →
      ⟪x,plain K Δ (shift z w)⟫_ℝ = ⟪x,plain K Δ z⟫_ℝ + L w := by
  intro z
  have hb : ∀ i, radius (z i) < 1/3 := by
    intro i
    fin_cases i
    · exact hr
    exact (radius_neg v).trans_lt hr
  have hz : Good z := by
    refine ⟨Matrix.injective_pair_iff_ne.mpr ?_,?_,fun i => (hb i).trans (by norm_num)⟩
    · intro h'
      have hn : (2:ℝ) • v = 0 := by rw [two_smul,← sub_neg_eq_add,← h',sub_self]
      exact smul_ne_zero two_ne_zero hv hn
    intro i
    fin_cases i <;> simp [z,hv]
  choose y hy hl using fun i => band_lowers h.conformal h.bounded hx i
  let L := slopeMap K Δ z y
  refine ⟨L,fun w hw hw' => ?_⟩
  have hfin := Set.finite_range (fun i => -z i)
  have ho : IsOpen (moves z) := Metric.isOpen_ball.sdiff hfin.isClosed
  have h₀ : (0 : Point 2) ∈ moves z := by
    refine ⟨Metric.mem_ball_self (by norm_num),?_⟩
    rintro ⟨i,hi⟩
    exact hz.2.1 i (neg_eq_zero.mp hi)
  have h₁ : w ∈ moves z := by
    refine ⟨by simpa only [Metric.mem_ball,dist_zero_right] using hw,?_⟩
    rintro ⟨i,hi⟩
    exact hw'.2.1 i (by simp only [shift,← hi,add_neg_cancel])
  let F := fun u => ⟪x,plain K Δ (shift z u)⟫_ℝ - L u
  have hh (u) (hu : u ∈ moves z) : HasFDerivAt F (0 : Point 2 →L[ℝ] ℝ) u := by
    have hg := good_move hz hb hu
    have ht (i) : ⟪y i,plain K Δ (shift z u)⟫_ℝ = ⟪y i,plain K Δ z⟫_ℝ :=
      hf.translate h (by linarith only [hd,he] : d-1<e+1) hv hr
        (by simpa only [Metric.mem_ball,dist_zero_right] using hu.1) hg (hy i)
    exact ((constant_derivative h hg hl ht).sub L.hasFDerivAt).congr_fderiv (sub_self L)
  have hp := ho.is_const_of_fderiv_eq_zero (connected_ball hfin)
    (show DifferentiableOn ℝ F (moves z) from
      fun u hu => (hh u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hh u hu).fderiv) h₁ h₀
  have he' : shift z 0 = z := by funext i; exact add_zero _
  unfold F at hp
  rw [he',map_zero,sub_zero] at hp
  exact sub_eq_iff_eq_add.mp hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word
end
