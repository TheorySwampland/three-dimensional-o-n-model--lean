module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Premise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the middle band use the three-center estimate and restore the product of the means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable (e : Premise F W f ω c z a H X t δ ε)
include e

theorem residual (hb : β ≤ δ) (he : 2*β ≤ ε) (hv : 0 < β)
    (hr : depth c/(2*t) ≤ r) :
    ‖F.position z‖ * |rest F W f ω z r| ≤
      scaled (gross X t) a H (depth c) (depth (F.position z-c)) β := by
  have hp := e.start
  have hq := e.size
  have hh : 0 ≤ 16*X := by positivity
  have hi : 0 ≤ X*t*(2*t)^4 := by positivity
  have h₀ : F.pair W.u W.v z f ω - vacuum F z =
      Sparse.rawPair F W f ω z - F.one W.u 0 f ω * F.one W.v z f ω := by
    rw [Sparse.rawPair,Frame.pair]
    ring
  unfold rest
  split
  · rw [h₀,sub_right_comm,sub_self,zero_sub,abs_neg]
    exact (mean e hb).trans (scaled_mono (depth_one _) (depth_one _) (by
      unfold gross; linarith only [hi,hh]))
  rename_i hz
  rw [sub_zero]
  by_cases hd : t*depth c ≤ ‖F.position z‖ ∨ t*depth (F.position z-c) ≤ ‖F.position z‖
  · exact (outside e hb hd).trans (scaled_mono (depth_one _) (depth_one _) (by
      unfold gross; exact le_add_of_nonneg_right (by positivity)))
  have hd := And.intro (lt_of_not_ge (not_or.mp hd).1) (lt_of_not_ge (not_or.mp hd).2)
  have h₁ : depth c/(2*t) ≤ depth (F.position z-c) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [second (F.position z) c,hd.2,
      le_mul_of_one_le_left (zero_le_one.trans (depth_one (F.position z-c))) hq]

  have h₂ : depth (F.position z-c) ≤ 2*t*depth c := by
    linarith only [first (F.position z) c,hd.1,
      le_mul_of_one_le_left (zero_le_one.trans (depth_one c)) hq]
  have hf := core ⟨hv,hb.trans e.band.2⟩ he (depth_one _) (depth_one c) hq hd.1.le
    (norm_nonneg _) h₂ (zero_le_one.trans hp)
    (e.central h₁ (hr.trans (le_of_not_ge hz)) hd.1.le)
  rw [h₀]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (norm_nonneg _)).trans ?_
  rw [mul_add]
  refine (add_le_add hf (mean e hb)).trans ?_
  have hm : X*t*(2*t)^4 + 2*X^2 ≤ gross X t := le_add_of_nonneg_left hh
  exact le_trans (le_of_eq (by unfold scaled; ring))
    (scaled_mono (depth_one _) (depth_one _) hm)

end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
