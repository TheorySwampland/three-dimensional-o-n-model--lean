module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Cross
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Interpolation at the centered, crossed partition functions
transfers exterior decay to the true derivative. -/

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

theorem transfer (hp : 0 < p) :
    ∃ A ≥ (1:ℝ), ∀ {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
      {i : Fin 3} {a C K D : ℝ}, 0 < F.ρ → IsBoundedObservable F.A →
      CompactSource f → CompactSource f' → CompactSource g →
      1 ≤ K → 0 ≤ C → D ∈ Ioc (0:ℝ) 1 →
      Series K (partition F f g) → Series K (partition F f' g) →
      Controlled C p (weighted F w a f ω J i g) →
      Controlled C p (weighted F v a f' ω J i g) →
      (∀ t ∈ Icc (0:ℝ) (1/2),
        |change F w a f ω J i g t - change F v a f' ω J i g t| ≤ C*D) →
      |derivative F w a f ω J i g - derivative F v a f' ω J i g| ≤
        A*K^2*C*D^(1/2:ℝ) := by
  obtain ⟨A,hA,h⟩ := Interpolate.forward hp (by norm_num : (1/2:ℝ) ∈ Ioo (0:ℝ) 1)
  refine ⟨16*A,by linarith only [hA],?_⟩
  intro F w v f f' g ω J i a C K D hρ hA hf hf' hg hk hc hd hs hs' hw hw' he
  have hK := zero_lt_one.trans_le hk
  have hD := hd.1
  have hi : Controlled (4*K^2*C) p (crossed F w v a f f' ω J i g) :=
    paired hc hk hw hw' hs hs'
  have hj : ∀ t ∈ Icc (0:ℝ) (1/2), |crossed F w v a f f' ω J i g t| ≤ 4*K^2*C*D := by
    intro t ht
    have ht' : t/2 ∈ Icc (0:ℝ) (1/2) :=
      ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
    have hh : crossed F w v a f f' ω J i g t =
        (change F w a f ω J i g (t/2)-change F v a f' ω J i g (t/2)) *
          partition F f g (t/2)*partition F f' g (t/2) := by unfold crossed weighted; ring
    rw [hh,abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul (he _ ht') (series_bound hs ht') (abs_nonneg _)
      (by positivity)) (series_bound hs' ht') (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hm := (h (by positivity) hd hi hj).derivative
    (derivative_crossed hρ hA hf hg hs hf' hs')
  rw [show (1-1/2:ℝ) = 1/2 by norm_num,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)] at hm
  linarith only [hm]

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
