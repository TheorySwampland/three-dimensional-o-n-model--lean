module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Model
import Mathlib.Tactic.Positivity

/-! All nonnegative unit perturbations keep one common chart schedule. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile (gain gain_pos codim)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_smooth cut_compact PositiveSource)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open QFTInfra.Foundation (Point)

namespace Chart

variable {F : Frame} {w : Window} {B C K L ρ m u r : ℝ}
    {g ω : Point 2 → ℝ} {c x y z : Point 2}

open Source.Expansion (affine)
open Moment.Trial (SourceData)

def price (K : ℝ) := 11*K*plain K+1

theorem price_pos (hk : 1 ≤ K) : 0 < price K := by
  have := plain_pos hk
  have h' := zero_lt_one.trans_le hk
  unfold price
  positivity

variable (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hw : 1 ≤ w.f)
include h s d hw

theorem perturb (hB : plain K+1 ≤ B) (hg : Test 1 x g) (hn : 0 ≤ g) :
    SourceData (F.source (cut w.f) ω) g B (price K) := by
  have he := hg.positive hn (le_refl 1)
  have hh := positive h s d hw
  constructor
  · intro t ht
    refine ⟨Source.Expansion.compact hh.toCompactSource he.toCompactSource t,fun y => ?_⟩
    rw [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨add_nonneg (hh.nonneg y) (mul_nonneg ht.1 (hn y)),
      (add_le_add (hh.range y).2
        ((mul_le_of_le_one_left (hn y) ht.2).trans (he.range y).2)).trans hB⟩
  intro t ht p q hd
  have hi := hg.smooth p q
  rw [div_one] at hi
  have hk := zero_lt_one.trans_le h.price.1
  have ha := amplitude_pos h.price.1 d.unit.1
  have hl := local_price h s d hw hd
  have hu := (mul_le_of_le_one_right ha.le (tail_mem d.size c q).2).trans
    (amplitude_le d.unit)

  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_comm,← mul_sub]
  rw [price,add_mul,one_mul]
  refine (abs_add_le ..).trans (add_le_add (hl.trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by positivity))
      (rpow_nonneg dist_nonneg _)
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hi

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
