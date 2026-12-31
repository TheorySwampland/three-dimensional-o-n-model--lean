module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Optics.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Translating an entire chart preserves the class of
decaying backgrounds and all relative masks. Thus the lattice
can always be sampled with the first site at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Critical.Interaction (radius)
open Mixed (Table)
open Stress.Fixed Critical NonGaussian
open Decay (density)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {t : ℕ → ℝ} {X : ℕ → Observable} {A : Table u ν t X}
    {f : Point 2 → ℝ} {a b : Decay.Reading}

theorem translate_density (y x : Point 2) :
    density (y+x) ≤ (8+2*‖y‖^2)^2 * density x := by
  have h₁ : radius x ≤ 2*(radius (y+x)+‖y‖) := by
    have ht := norm_sub_le (y+x) y
    rw [add_sub_cancel_left] at ht
    linarith only [Collision.Ring.radius_le_two_norm x,ht,Collision.norm_le_radius (y+x)]
  have h₂ : 1 + radius x ^ 2/4 ≤ (8+2*‖y‖^2)*(1+radius (y+x)^2/4) := by
    have ht := (norm_nonneg _).trans (Collision.norm_le_radius x)
    linarith only [pow_le_pow_left₀ ht h₁ 2,sq_nonneg (radius (y+x)-‖y‖),
      mul_nonneg (sq_nonneg ‖y‖) (sq_nonneg (radius (y+x)))]
  unfold density Equator.Quiet.Sphere.weight
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,rpow_neg (by positivity),
    rpow_neg (by positivity),rpow_natCast,rpow_natCast]
  rw [← div_eq_mul_inv,inv_le_iff_one_le_mul₀ (by positivity)]
  have h₃ := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + radius x ^ 2/4) h₂ 2
  field_simp
  push_cast
  linarith only [h₃]

theorem Whole.move (h : Whole f) (y : Point 2) : Whole (fun x => f (y+x)) := by
  obtain ⟨M,hM,hm⟩ := h
  have hp : 0 < M * (8+2*‖y‖^2)^2 := by positivity
  refine ⟨_,hp,hm.size,hp,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    hm.measurable.comp (measurable_const.add measurable_id),fun x => ?_⟩
  rw [mul_assoc]
  exact (hm.bound _).trans (mul_le_mul_of_nonneg_left (translate_density y x) hM.le)

theorem translation (A : Table u ν t X) (ht : Tendsto t u atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hx : Mixed.Scalar u t X)
    (hf : Whole f) (x : Point 2) :
    Conformal A 0 (x + ·) (fun _ => 1) (fun z => f (x+z)) f := by
  refine ⟨?_,?_,hf.move x,hf,by simp⟩
  · intro m v _ z hz hk
    exact Cloud.translates A ht hν hx (d := 0) x v hz hk
  refine ⟨.of_forall fun _ => one_pos,(add_right_injective x).injOn,fun v => ?_⟩
  simp only [one_pow,one_mul,integral_add_left_eq_self]

def Forms (a : Decay.Reading) := Cap a.scalar ∧ Cap a.spin

theorem Forms.matches (h : Forms a) (x z : Point 2) :
    Matches 0 (x + ·) (fun _ => 1) z a a := by
  exact ⟨⟨h.1,h.1,by simp⟩,⟨h.2,h.2,by simp⟩,by simp⟩

theorem translate_pair (A : Table u ν t X) (ht : Tendsto t u atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hx : Mixed.Scalar u t X)
    (hf : Whole f) {x y : Point 2} (hxy : x ≠ y) (ha : Forms a) (hb : Forms b) :
    Decay.pair A (fun z => f (x+z)) 0 (y-x) a b = Decay.pair A f x y a b := by
  have hh := (translation A ht hν hx hf x).pair one_pos one_pos
    (show (0 : Point 2) ≠ y-x from (sub_ne_zero.mpr hxy.symm).symm)
    (ha.matches x _) (hb.matches x _)
  simpa only [add_zero,add_sub_cancel,one_pow,one_mul] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Optics
end
