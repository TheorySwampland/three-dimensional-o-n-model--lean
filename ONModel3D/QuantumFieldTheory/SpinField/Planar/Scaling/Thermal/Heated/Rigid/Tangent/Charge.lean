module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Window
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! The compact table can be removed uniformly along a moving
configuration: all its opposite pairs are bounded by the
corresponding critical pairs. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram
open Insertion (Base)
open Equator.Rigid (factor)
open Dipole (corr)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {u n : ℕ → ℕ} {hu : ∀ i, 0 < u i} {s : ℕ → ℝ} {k M : ℕ}

open StatisticalMechanics
open Stress (position)
open Exterior (gridWord)
open Reheat (row)
open Reheat.Reconstruction (ends)
open NonGaussian.Bridge.Arm (readCharge)

variable {X : Config 2 (k+k)} {x : ℕ → Fin (k+k) → Site}

theorem ambient_row (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hs : Tendsto s atTop (𝓝[≥] 0)) :
    ∀ᶠ i in atTop, Detect.Row (temperature betaChi (Unit.T ν) (u i) (s i))
      (row (Unit.T ν) (s i) (u i)) := by
  obtain ⟨hs',hp⟩ := tendsto_nhdsWithin_iff.mp hs
  filter_upwards [hm.1.tendsto_atTop.eventually (Insertion.eventual_row b.free b.nonzero
    b.recovers 1),hs'.eventually_le_const zero_lt_one,hp] with i hi hj hk
  exact hi _ ⟨hk,hj⟩

theorem ambient_pairs (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hs : Tendsto s atTop (𝓝[≥] 0)) (hi : Function.Injective X)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i) atTop (𝓝 X)) :
    ∃ D ≥ (0:ℝ), ∀ᶠ i in atTop, ∀ a c : Fin k, factor ν S p (u i) (hu i) *
      spinTwoPoint (row (Unit.T ν) (s i) (u i)) (x i (c.natAdd k) - x i (a.castAdd k)) ≤ D := by
  let F (a c : Fin k) := Reheat.kernel Q (X (c.natAdd k) - X (a.castAdd k))
  obtain ⟨D,hD⟩ := (Set.finite_range fun z : Fin k × Fin k => F z.1 z.2).bddAbove
  refine ⟨max 0 (D+1),le_max_left _ _,eventually_all.mpr fun a => eventually_all.mpr fun c => ?_⟩
  let d i := x i (c.natAdd k) - x i (a.castAdd k)
  have hd : Tendsto (fun i => position (reciprocal (u i) (hu i)) (d i)) atTop
      (𝓝 (X (c.natAdd k) - X (a.castAdd k))) := by
    refine ((tendsto_pi_nhds.mp hx _).sub (tendsto_pi_nhds.mp hx _)).congr fun i => ?_
    funext j
    simp only [d,position,Function.comp_apply,Pi.sub_apply,Int.cast_sub,mul_sub]
  have he : c.natAdd k ≠ a.castAdd k := by
    intro e
    have := congrArg Fin.val e
    simp only [Fin.val_natAdd,Fin.val_castAdd] at this
    omega
  have hc : HasFieldLimit atTop (fun i => law (XY.freeState betaChi) S (probeUnit ν S p)
      (reciprocal (u i) (hu i))) Q := by
    rw [← free_unique b.free NonGaussian.Threshold.free_at_chi]
    exact hm.2
  have ht := Reheat.tendsto_kernel b.free hS b.nonzero (vanishing_reciprocal hm.1 hu)
    (β := fun _ => betaChi) (Eventually.of_forall fun _ =>
      ⟨NonGaussian.Threshold.betaChi_pos,le_rfl⟩) hc (sub_ne_zero.mpr (hi.ne he)) hd
  filter_upwards [ambient_row b hm hs,ht.eventually_le_const (lt_of_le_of_lt
    (hD (Set.mem_range_self (a,c))) (lt_of_lt_of_le (lt_add_one D) (le_max_right _ _)))]
    with i hi' hj
  exact (mul_le_mul_of_nonneg_left (PhaseDiagram.Threshold.free_twoPoint_mono hi'.pos.le hi'.le
    (d i)) (sq_nonneg _)).trans hj

theorem balanced_limit (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hs : Tendsto s atTop (𝓝[≥] 0)) (hi : Function.Injective X) (hb : ∀ j, ‖X j‖ < 1)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i) atTop (𝓝 X)) :
    Tendsto (fun i => factor ν S p (u i) (hu i)^k *
      (readCharge (row (Unit.T ν) (s i) (u i)) (Heat.Sign.charge (ends k) (x i)) -
        readCharge ν (Heat.Sign.charge (ends k) (x i)))) atTop (𝓝 0) := by
  obtain ⟨D,hD,hd⟩ := ambient_pairs b hm hs hi hx
  have hz : ∀ᶠ i in atTop, ∀ j, x i j ∈ box (u i) := by
    refine eventually_all.mpr fun j => ?_
    filter_upwards [(tendsto_pi_nhds.mp hx j).norm.eventually_le_const (hb j)] with i h
    change ‖position (reciprocal (u i) (hu i)) (x i j)‖ ≤ 1 at h
    erw [norm_sample_site (reciprocal (u i) (hu i)) (x i j),reciprocal] at h
    exact mem_box_norm.mpr (((inv_mul_le_iff₀ (Nat.cast_pos.mpr (hu i))).mp h).trans
      (by rw [mul_one]))
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨M,hM⟩ := (Exterior.truncate b.free hS b.nonzero b.oneArm hm.1.tendsto_atTop hu
    ((ambient_row b hm hs).mono fun _ h => ⟨h.pos.le,h.le⟩)
    (fun i (a : Fin k) => x i (a.castAdd k)) (fun i (c : Fin k) => x i (c.natAdd k))
    (hz.mono fun _ h _ => h _) (hz.mono fun _ h _ => h _) hD hd (half_pos hε)).exists
  have ht := table_movement b hm hi hb hx (tendsto_nhdsWithin_iff.mp hs).1 M
  filter_upwards [hM,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi' hj
  have he : Collision.cell (reciprocal (u i) (hu i)) ∘
      position (reciprocal (u i) (hu i)) ∘ x i = x i :=
    funext fun j => Insertion.cell_position _ _
  rw [Real.dist_eq,sub_zero,Exterior.compact,he] at hj
  rw [Real.dist_eq,sub_zero,mul_sub,← Exterior.gridWord_eq]
  rw [abs_sub_comm] at hi'
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hi' hj).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
