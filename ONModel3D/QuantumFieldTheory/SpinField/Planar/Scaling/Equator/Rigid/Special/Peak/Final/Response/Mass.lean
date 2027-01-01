module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Forward.Cut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Divide the analytic envelope by the actual mass before
using the series coefficient bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}

theorem normalize (h : Window F P f g M) (hm : M = F.mass f)
    {Y : ℝ → ℝ} (hy : Series (K * (turn P M)^2) Y) :
    Series (K * P.C^2) (fun t => Y t / (F.mass f)^2) := by
  have hp := zero_lt_one.trans_le
    (Frame.mass_one P.free h.smooth h.base.toCompactSource h.base.nonneg)
  refine ((hy.scale ((F.mass f)^2)⁻¹).mono ?_).congr (fun t _ => by rw [div_eq_inv_mul])
  rw [abs_of_pos (inv_pos.mpr (pow_pos hp _)),turn,hm]
  exact le_of_eq (by field_simp)

theorem Window.square_normalized (h : Window F P f g M) (hm : M = F.mass f) :
    Series (4*P.C^2) (fun t => F.mass (affine f g (t/2))^2 / (F.mass f)^2) := by
  apply normalize h hm
  refine ((h.mass.product h.mass).mono (le_of_eq (by ring))).congr fun t _ => ?_
  rw [sq]

theorem adjusted_normalized (h : Line F S a l q x b u v z f 0 ω)
    (hw : Window F S.P f g S.M) (hr : r ∈ Icc l b) (hm : S.M = F.mass f) (V : ℝ) :
    Series ((8*S.high^2*r^(-(14:ℝ))+4*|V|)*S.P.C^2)
      (fun t => adjusted F a u v z f g ω V r t / (F.mass f)^2) := by
  apply normalize hw hm
  have he := (cut_series h hw hr).sub ((hw.mass.product hw.mass).scale V)
  refine (he.mono (le_of_eq (by ring))).congr fun t _ => ?_
  simp only [adjusted,zero_mul,sub_zero,sq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
