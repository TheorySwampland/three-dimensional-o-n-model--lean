module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Middle.Blank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Test the largest local perturbation with the constant observable and use positivity for every intermediate dose. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource CompactSource Edge cut cut_one cut_zero cut_mem)
open Equator.Quiet.Profile.Price (Paid Hole)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed (Observable)
open Expansion (Series Schedule Segment Line affine raw adjusted weighted response)
open scoped Topology
open Stress.Fixed
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile.Insertion (dyadic dyadicCost dyadicCost_ge)
open Outer (hole index)
open Band (Thin Guard Allow)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {F : Frame} {B C D E K L M N R T H A q b d p a l r x u v w ε σ κ t : ℝ}
    {f g ω : Point 2 → ℝ} {z : Site} {P : Pricing F.ν B}
    {S : Schedule F.ν B}


open Price (bundle)
open Stress.Fixed.Gap.Screen.Positive.Exterior (moved_box)

theorem Window.mass_one (h : Window F P f g M) : F.mass (affine f g 1) ≤ turn P M := by
  have ht := h.test (q := Fin.elim0) (s := (Finset.univ : Finset (Fin 0)))
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  rw [show bundle Fin.elim0 Finset.univ 1 = 1 by funext σ; simp [bundle]] at ht
  have hp := ht 1 abs_one (fun _ => 1) continuous_const (fun _ => abs_one.le)
  apply le_trans (le_abs_self _)
  simpa only [Finset.univ_eq_empty,Finset.prod_empty,one_mul,Expansion.raw,
    Pi.mul_apply,Pi.one_apply,Function.comp_apply,Frame.mass] using hp

namespace Middle.Patch

variable {U : ℝ} (h : Patch F S z f M U b R)
    (hs : Stage F S z ω a l q x b u v R ε)

include h hs

theorem window : Window F S.P (base F z f) (bump F z f R) U := by
  have hf := h.source.blank F (1/100) z
  refine ⟨hs.ready.smooth,hf,h.positive_bump hs.distance (by linarith only [hs.far]),
    (Frame.mass_mono S.P.free hs.ready.smooth hf.toCompactSource h.source.toCompactSource
      hf.nonneg (Frame.blank_le h.source.nonneg _ _ _)).trans h.mass,
    ⟨z,?_⟩,by rw [one_mul]; exact one_le_exp hs.ready.time,hs.size⟩
  have hh := Frame.covers_removed hs.ready.smooth hs.ready.large
    (by linarith only [hs.fine] : F.ρ ≤ 1/100) z f
  have hz := hh.mono (moved_box z (Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (by norm_num : (8:ℝ)*(1/100) ≤ 1) (exp_pos F.t).le)))
  intro y hy
  exact hz y fun he => hy (by simp only [bump,Pi.smul_apply,he,smul_zero])

theorem line (ht : t ∈ Icc (0:ℝ) 1) :
    Line F S a l q x b u v z (moved F z f R t) 0 ω := by
  have hh {w} (hw : w ∈ Icc (0:ℝ) 1) := h.moved_positive hs.distance (by linarith only [hs.far]) hw
  have hw := h.window hs
  refine hs.single (hh ht) ?_ (h.regular hs ht)
  refine (Frame.mass_mono S.P.free hs.ready.smooth (hh ht).toCompactSource
    (hh ⟨zero_le_one,le_rfl⟩).toCompactSource (hh ht).nonneg ?_).trans
    (hw.mass_one.trans h.cap)
  intro y
  simp only [moved,affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,one_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (hw.direction.range y).1 ht.2)

theorem at_zero :
    |F.pair u v z (base F z f) ω / a^2| * S.M^2 ≤ R^(-4-12*ε) := by
  have he := h.line hs (show (0:ℝ) ∈ Icc 0 1 by norm_num)
  rw [start] at he
  exact hs.removed he (h.thin.blank h.source _ _ _) h.nonneg h.high (blank F f z)

end Middle.Patch

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
