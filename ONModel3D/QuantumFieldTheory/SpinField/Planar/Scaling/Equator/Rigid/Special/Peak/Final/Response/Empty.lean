module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Remove the direct probe when both end marks use holes. -/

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

open Stress.Fixed
open Expansion (sensorPrice Family Posted Leg Mark)
open Price (Exponential Packing Hole bundle envelope mean)
open Source.Insertion (point_bounded)
open Equator.Quiet.Profile.Insertion (expense)

variable {U : Finset Site} {X Y : Observable}

theorem empty_probe (F : Frame) {B : ℝ} (P : Pricing F.ν B) :
    Probe F P ∅ 1 1 := by
  refine ⟨.of_continuous continuous_const,fun _ _ _ => rfl,?_⟩
  intro D α Z r _ he _ Y hY hy
  rw [one_mul]
  refine (Price.mean_mono _ _ hY.abs (Price.envelope_bounded he.bounded r) ?_).trans he.bound
  intro σ
  have ht : 1 ≤ 2 / r := (le_div_iff₀ he.range.1).mpr
    (by rw [one_mul]; exact he.range.2.trans one_le_two)
  have hh := hy σ
  rw [Pi.one_apply,abs_one,one_mul] at hh
  exact hh.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left (abs_nonneg _) ht))

namespace Patch

variable (h : Patch F P f g M)
include h

theorem test {ι : Type} {s : Finset ι} {q : ι → Hole}
    (ha : ∀ i ∈ s, Expansion.Avoids F f g (q i))
    (hj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (q i).guard (q j).guard) :
    Expansion.Test F f g (bundle q s 1) ((∏ i ∈ s, P.A * (q i).charge) * turn P M) := by
  simpa only [mul_one] using (empty_probe F P).test h ha (fun _ _ => by simp) hj

theorem mass : Series (turn P M + turn P M) (fun t => F.mass (affine f g t)) := by
  have he := (empty_probe F P).direct h
  simpa only [Expansion.raw,Pi.one_apply,one_mul,Frame.mass] using he

theorem factor {q : ℝ → ℝ} (hq : Series N q) (c : ℝ) (p : Point 2) :
    Series (2 * B * |c| * N) (fun t => (c * affine f g (t/2) p) * q t) := by
  refine ((hq.affine (f p) (g p/2)).scale c).mono ?_ |>.congr (fun t _ => ?_)
  · rw [← mul_assoc,mul_comm (2*B)]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) hq.nonneg
    rw [abs_of_nonneg (h.base.range p).1,abs_of_nonneg (div_nonneg (h.direction.range p).1
      (by norm_num))]
    linarith only [(h.base.range p).2,(h.direction.range p).1,(h.direction.range p).2]
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
