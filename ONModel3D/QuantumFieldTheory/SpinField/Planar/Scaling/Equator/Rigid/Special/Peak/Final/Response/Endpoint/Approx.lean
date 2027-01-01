module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Endpoint.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Endpoint.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Approximation at a single endpoint pair in a finite distance band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Source.Expansion (Family affine Series Line Schedule)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient)

namespace Endpoint

open Source.Tail (Patch)
open Moment.Trial (Run Budget schedule)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Variation (Power)

variable {F : Frame} {a B C H K l r d q x b u v p M t R : ℝ} {z : Site}
    {S : Schedule F.ν B} {f g ω : Point 2 → ℝ} {n : ℕ}
    {G : Primitive.Control} {Y : Shell F.ν B G} {w : Window}
    {J : Site → ℝ} {i : Fin 3} {e : Mode}


def curve (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ)
    (e : Mode) (z : Site) (t : ℝ) :=
  pair F a w.u w.v z (affine f g (t/2)) ω e * partition F f g t

def amount {ν : Construction.Mesh.Grid.Law} {B : ℝ} (S : Schedule ν B) (r : ℝ) :=
  8*(cost S)^2*r^(-(14:ℝ))*S.P.C^2

def loss {ν : Construction.Mesh.Grid.Law} {B : ℝ} (S : Schedule ν B) (b r : ℝ) :=
  3*S.N*cash S*cash S*b^(-(10:ℝ))*r^(S.σ/2)*(8*S.P.C^2)

theorem approx (h : Trial.Run F S a l q x b w.u w.v z f g ω (S.P.C^2))
    (hw : Patch F S.P f g S.M) (hm : S.M = F.mass f) (hq : q ≤ 1/8)
    (hr : r ∈ Ioc (0:ℝ) b) (e : Mode) :
    Trim.Approx (amount S r) (loss S b r) (curve F w a f ω g e z) := by
  rcases le_total l r with hl|hl
  · refine ⟨_,moved_series h.line hw hm e ⟨hl,hr.2⟩,fun t ht => ?_⟩
    have he := comparison h hq ⟨hl,hr.2⟩ ht e
    have hd : |partition F f g t| ≤ 8*S.P.C^2 :=
      (series_bound h.envelope.mass ht).trans_eq (by ring)
    rw [curve,← sub_mul,abs_mul]
    exact mul_le_mul he hd (abs_nonneg _) ((abs_nonneg _).trans he)
  refine (Trim.Approx.exact_series (measured h.line hw hm e)).mono ?_ ?_
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hr.1 hl (by norm_num)) (by positivity)) (sq_nonneg _)
  have hb := hr.1.trans_le hr.2
  have hp := hr.1
  have hn := S.separate
  have hc := cash_nonneg (S := S)
  unfold loss
  positivity

end Endpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
