module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Affine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Signed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer a narrow positive estimate to all signed unit directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

variable {d C : ℝ}

theorem derivative_linear (hρ : 0 < F.ρ) (hA : IsBoundedObservable F.A)
    (hf : CompactSource f) :
    Test.Linear (fun g => derivative F w a f ω J i (d • g)) x := by
  intro h hh p
  dsimp only
  let j := Test.patch h (Test.hat p)
  let k := Test.patch h (Test.rest p)
  have hj : CompactSource j := (hh.patch_test (Test.hat_mem _) (Test.hat_smooth _)).compact
  have hk : CompactSource k := (hh.patch_test (Test.rest_mem _) (Test.rest_smooth _)).compact
  rw [derivative_smul hρ hA hf hh.compact,derivative_smul hρ hA hf hj,
    derivative_smul hρ hA hf hk]
  have hs := Source.Expansion.compact hj hk 1
  rw [affine,one_smul] at hs
  have he : h = (5:ℝ) • (j+k) := (Test.patch_eq p h).symm
  change d * derivative F w a f ω J i h =
    5 * (d * derivative F w a f ω J i j + d * derivative F w a f ω J i k)
  conv_lhs => rw [he, derivative_smul hρ hA hf hs, derivative_add hρ hA hf hj hk]
  ring

theorem derivative_bound :
    ∃ K ≥ (1:ℝ), ∀ {F : Frame} {w : Window} {a d C t : ℝ}
      {f ω g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3} {x : Point 2},
      0 < F.ρ → IsBoundedObservable F.A → CompactSource f →
      d ∈ Icc (0:ℝ) 1 → 0 ≤ t → 0 ≤ C →
      Test.Checks (fun h => derivative F w a f ω J i (d • h)) x C →
      Test 1 x g → |derivative F w a f ω J i (t • (d • g))| ≤ K*t*C := by
  obtain ⟨K,hK,h⟩ := Test.localize
  refine ⟨2*K,by linarith only [hK],?_⟩

  intro F w a d C t f ω g J i x hρ hA hf hd ht hC hc hg
  obtain ⟨j,k,hj,hj',hk,hk',rfl⟩ := hg.split
  have he := h x _ C (derivative_linear hρ hA hf) hc hC
  have hm := (abs_sub ..).trans (add_le_add (he _ hj hj') (he _ hk hk'))
  rw [smul_sub,derivative_sub hρ hA hf (hj.shrink hd).compact (hk.shrink hd).compact,
    abs_mul,abs_of_nonneg ht]
  exact (mul_le_mul_of_nonneg_left hm ht).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
