module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Perturb.Estimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Interpolate against the actual real bound, including bounds below one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Source.Lattice (Window)
open Source.Expansion (affine)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {n : ℕ}

variable {γ ε j κ Q Z : ℝ}
open Source.Expansion (Series)
open Moment.Interpolate (Controlled)

theorem enlarge {h : ℝ → ℝ} (hc : Controlled C p h) (he : C ≤ D) :
    Controlled D p h := by
  intro t ht
  obtain ⟨g,hg,hm⟩ := hc t ht
  exact ⟨_,hg.mono (mul_le_mul_of_nonneg_right he (rpow_nonneg ht.1.le _)),
    fun u hu => (hm _ hu).trans (mul_le_mul_of_nonneg_right he ht.1.le)⟩

theorem ratio (hU : 2000 ≤ U) (hc : 0 ≤ C) (hc' : C ≤ U^j)
    (hj : 0 ≤ j) (hD : U^(-(4:ℝ)) ≤ D)
    (he : 0 < ε) :
    (C+D)*(D/(C+D))^(1-ε) ≤ D * U^((j+5)*ε) := by
  have hu : 1 ≤ U := by linarith only [hU]
  have hp := zero_lt_one.trans_le hu
  have hd := (rpow_pos_of_pos hp _).trans_le hD
  have hm : C/D ≤ U^(j+4) := by
    rw [rpow_add hp]
    refine (show C/D ≤ U^j / U^(-(4:ℝ)) by gcongr).trans_eq ?_
    rw [rpow_neg hp.le,div_inv_eq_mul]
  have hh : (C+D)/D ≤ U^(j+5) := by
    rw [add_div,div_self hd.ne',show j+5 = j+4+1 by ring,rpow_add hp,rpow_one]
    have ht := one_le_rpow hu (by linarith only [hj] : 0 ≤ j+4)
    refine (add_le_add hm ht).trans ?_
    rw [← mul_two]
    exact mul_le_mul_of_nonneg_left (by linarith only [hU]) (zero_le_one.trans ht)
  have ha : 0 < C+D := by positivity
  have hi : (C+D)*(D/(C+D))^(1-ε) = D*((C+D)/D)^ε := by
    rw [rpow_sub (div_pos hd ha),rpow_one,div_rpow hd.le ha.le,div_rpow ha.le hd.le]
    field_simp
  rw [hi,rpow_mul hp.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hh he.le) hd.le

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
