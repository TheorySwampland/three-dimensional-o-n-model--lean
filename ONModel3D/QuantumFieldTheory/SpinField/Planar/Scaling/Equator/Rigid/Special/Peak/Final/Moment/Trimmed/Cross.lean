module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Product
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cross multiplication of the two partition functions preserves
controlled approximation on a half interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}

theorem paired {b b' h h' : ℝ → ℝ}
    (hc : 0 ≤ C) (hk : 1 ≤ K)
    (hb : Controlled C p b) (hb' : Controlled C p b')
    (hh : Series K h) (hh' : Series K h') :
    Controlled (4*K^2*C) p (fun t => b (t/2)*h' (t/2)-b' (t/2)*h (t/2)) := by
  intro r hr
  obtain ⟨u,hu,hu'⟩ := hb r hr
  obtain ⟨v,hv,hv'⟩ := hb' r hr
  have hp := zero_lt_one.trans_le hk
  have he := le_self_pow₀ hk (by decide : (2:ℕ) ≠ 0)
  have hr' := hr.1
  refine ⟨_,((hu.product hh').sub (hv.product hh)).mono ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C*r^(-p)),
      show 0 ≤ K*C*r^(-p) by positivity]
  intro t ht
  have ht' : t/2 ∈ Icc (0:ℝ) (1/2) := ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
  rw [sub_sub_sub_comm,← sub_mul,← sub_mul]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (hu' _ ht') (series_bound hh' ht') (abs_nonneg _)
    (by positivity)) (mul_le_mul (hv' _ ht') (series_bound hh ht') (abs_nonneg _)
      (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ C*r)]

def crossed (F : Frame) (w v : Window) (a : ℝ) (f f' ω : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (g : Point 2 → ℝ) (t : ℝ) :=
  weighted F w a f ω J i g (t/2)*partition F f' g (t/2) -
    weighted F v a f' ω J i g (t/2)*partition F f g (t/2)

theorem product (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hs : Series K (partition F f g))
    (hf' : CompactSource f') (hs' : Series K (partition F f' g)) :
    HasDerivAt (fun t => weighted F w a f ω J i g t * partition F f' g t)
      (derivative F w a f ω J i g/2) 0 := by
  have hp : 0 < F.mass f' := Source.Insertion.mass_pos (Frame.covered_weight hρ hf')
  have he : partition F f' g 0 = 1 := by
    simp only [partition,Source.Expansion.affine,zero_div,zero_smul,add_zero,
      div_self (pow_ne_zero 2 hp.ne')]
  have hh := (derivative_weighted (w := w) (a := a) (J := J) (i := i) (ω := ω)
    hρ hA hf hg hs).mul hs'.differentiableAt.hasDerivAt
  have hz : weighted F w a f ω J i g 0 = 0 := by rw [weighted,change_zero,zero_mul]
  rw [hz,he,mul_one,zero_mul,add_zero] at hh
  exact hh

theorem derivative_crossed (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) (hg : CompactSource g) (hs : Series K (partition F f g))
    (hf' : CompactSource f') (hs' : Series K (partition F f' g)) :
    HasDerivAt (crossed F w v a f f' ω J i g)
      ((derivative F w a f ω J i g-derivative F v a f' ω J i g)/4) 0 := by
  have hd := (product (w := w) (a := a) (J := J) (i := i) (ω := ω)
    hρ hA hf hg hs hf' hs').sub
      (product (w := v) (a := a) (J := J) (i := i) (ω := ω) hρ hA hf' hg hs' hf hs)
  have ht := (hasDerivAt_id' (0:ℝ)).div_const 2
  rw [← zero_div (2:ℝ)] at hd
  refine (hd.comp 0 ht).congr_deriv ?_
  ring

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
