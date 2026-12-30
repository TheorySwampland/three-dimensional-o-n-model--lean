module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.Tactic.Positivity

/-! Exact conversion of the finite lattice sum to an integral over
half-open cells, and convergence of the sampled site when the test
position moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Selection.Speed (spacing)
open Equator.Quiet.Profile.Insertion (cut)

def siteAt (F : Frame) (x : Point 2) := Collision.cell (spacing F.t) x

theorem site_measurable (F : Frame) : Measurable (siteAt F) :=
  Collision.measurable_cell _

theorem position_limit {ι : Type*} {l : Filter ι} {F : ι → Frame} {x : ι → Point 2}
    {y : Point 2} (ht : Tendsto (fun i => (F i).t) l atTop) (hx : Tendsto x l (𝓝 y)) :
    Tendsto (fun i => (F i).position (siteAt (F i) (x i))) l (𝓝 y) := by
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht)
  exact hx.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (.of_forall fun i => by rw [dist_comm]; exact (F i).position_dist (x i)) he)

theorem cell_change (F : Frame) (D : Finset Site) (f : Site → ℝ)
    (he : ∀ z ∉ D, f z = 0) :
    Integrable (fun x => f (siteAt F x)) ∧
      (∫ x, f (siteAt F x)) = ∑ z ∈ D, ((exp F.t)^3)⁻¹ * f z := by
  let S (z : Site) := Critical.cell (spacing F.t) z
  let g (z : Site) (x : Point 2) := (S z).indicator (1 : Point 2 → ℝ) x * f z
  have hm (z : Site) : MeasurableSet (S z) :=
    (measurableSet_singleton z).preimage (site_measurable F)
  have hv (z : Site) : volume.real (S z) = ((exp F.t)^3)⁻¹ := by
    rw [Measure.real, show S z = Critical.cell (spacing F.t) z by rfl, volume_cell]
    change exp (-F.t)^3 = _
    rw [exp_neg, inv_pow]
  have hi (z : Site) (_ : z ∈ D) : Integrable (g z) := by
    have hp : 0 < (volume (S z)).toReal := by
      change 0 < volume.real (S z)
      rw [hv]
      positivity
    refine Integrable.mul_const ?_ (f z)
    exact (integrable_indicator_iff (hm z)).mpr
      (integrableOn_const (ENNReal.toReal_pos_iff.mp hp).2.ne)
  have hs : (fun x => f (siteAt F x)) = fun x => ∑ z ∈ D, g z x := by
    funext x
    rw [Finset.sum_eq_single (siteAt F x)]
    · dsimp only [g]
      rw [Set.indicator_of_mem (show x ∈ S (siteAt F x) from rfl), Pi.one_apply, one_mul]
    · intro z _ hz
      dsimp only [g]
      rw [Set.indicator_of_notMem (show x ∉ S z from Ne.symm hz), zero_mul]
    · intro hz
      dsimp only [g]
      rw [he _ hz, mul_zero]
  rw [hs]
  refine ⟨integrable_finsetSum D hi, ?_⟩
  rw [integral_finsetSum D hi]
  refine Finset.sum_congr rfl fun z _ => ?_
  dsimp only [g]
  rw [integral_mul_const, integral_indicator_one (hm z), hv]

variable {F : Frame} {w : Window}

theorem moment_cell (hw : 0 < w.L) (t s ε h : ℝ) (x : Point 2) (u : ℝ) :
    let f := fun y => entry F w t s ε h x u (siteAt F y)
    Integrable f ∧ (∫ y, f y) = moment F w t s ε h x u := by
  refine cell_change F _ _ ?_
  intro z hz
  have he := (F.clip_cut hw).support z hz
  rw [Frame.clip] at he
  have hu : cut w.L (F.position z) = 0 :=
    (mul_eq_zero.mp he).resolve_right (by positivity)
  simp only [entry, coefficient, hu, zero_mul]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
