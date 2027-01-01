module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Offset.Delta
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At a unit larger than one the unscaled source still has a
uniform local price. Split its direction only after cutting off
the source so that each piece has a uniform mixture bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Insertion (drive driveTest)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}

open Moment.Chart (plain amplitude tail amplitude_pos amplitude_le tail_mem)
open Moment.Trial (SourceData Length Budget)
open Source.Expansion (affine)

theorem amplitude_bound (hk : 1 ≤ K) (d : Range 1 ρ L c x m) (y : Point 2) :
    amplitude K ρ * tail L c y ≤ plain K :=
  (mul_le_of_le_one_right (amplitude_pos hk d.unit.1).le
    (tail_mem d.size c y).2).trans (amplitude_le d.unit)

variable (h : Optics.Constants F.ν K) (s : Shape 1 ρ L c ω) (d : Range 1 ρ L c x m)
    (hw : 1 ≤ w.f)
include h s d hw

theorem driven (hb : 1 ≤ B) (hg : Test B x g) (hr : 1+4*w.f ≤ R)
    (hc : Chart.cost K*plain K ≤ R) :
    Signed (driveTest F (F.source (cut w.f) ω) ω g) R := by
  have hk := zero_lt_one.trans_le h.price.1
  have hp := Chart.plain_pos h.price.1
  have hl := (mul_le_mul_of_nonneg_right (Chart.cost_ge h.price.1) hp.le).trans hc
  refine ⟨by linarith only [hw,hr],?_,fun y => ?_,fun y z hd => ?_⟩
  · intro y hy
    have hh : ‖y‖ < 4*w.f := by
      by_contra! hh
      exact hy (by simp [driveTest,drive,Frame.source,cut_zero (zero_lt_one.trans_le hw) hh])
    exact (add_le_add le_rfl hh.le).trans hr
  · rw [driveTest,Pi.mul_apply,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hg.bounded y)).trans
      ((Chart.driven h s d w y).trans
        ((mul_le_mul_of_nonneg_left (amplitude_bound h.price.1 d y) hk.le).trans hl))
  rw [driveTest,Pi.mul_apply,Pi.mul_apply,mul_comm _ (g y),mul_comm _ (g z)]
  have hu := Optics.product (hg.bounded y) (Chart.driven h s d w z)
    (Chart.change h s d hw hd)
    (M := (11*K*K+10*K)*(amplitude K ρ * tail L c z))
    (show |g y-g z| ≤ 1*dist y z^(1/8:ℝ) by rw [one_mul]; exact test_change hg hb y z)
  refine hu.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (amplitude_bound h.price.1 d z)
    (hk.le.trans (Chart.cost_ge h.price.1))).trans hc)
  unfold Chart.cost
  exact le_of_eq (by ring)

theorem perturb (hB : plain K+1 ≤ A) (hg : Positive g) :
    SourceData (F.source (cut w.f) ω) g A (Chart.price K) := by
  have he := hg.source
  have hh := Chart.positive h s d hw
  constructor
  · intro t ht
    refine ⟨Source.Expansion.compact hh.toCompactSource he.toCompactSource t,fun y => ?_⟩
    rw [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact ⟨add_nonneg (hh.nonneg y) (mul_nonneg ht.1 (he.nonneg y)),
      (add_le_add (hh.range y).2
        ((mul_le_of_le_one_left (he.nonneg y) ht.2).trans (he.range y).2)).trans hB⟩
  intro t ht y z hd
  have hk := zero_lt_one.trans_le h.price.1
  simp only [affine,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_comm,← mul_sub]
  rw [Chart.price,add_mul,one_mul]
  refine (abs_add_le ..).trans (add_le_add ((Chart.local_price h s d hw hd).trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (amplitude_bound h.price.1 d z) (by positivity)) (by positivity)
  rw [abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (hg.holder y z hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
