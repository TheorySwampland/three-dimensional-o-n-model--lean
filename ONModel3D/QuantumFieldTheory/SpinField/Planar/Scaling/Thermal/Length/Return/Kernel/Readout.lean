module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Kernel.Close
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointVector

/-! A readout on the chosen dyadic tail is equivalent to a common
limit along sequences of separated tuples. The order of occurrences
is retained when several labels have the same center. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Collision Filter QFTInfra.Foundation
open FirstZero.Return (Tail)
open Cloud (close_ofFn nodup_ofFn_append)
open scoped Topology

variable {U : Tail} {ν : Path} {z : UnitFn} {k l : ℕ}
    {x : Fin k → Point 2} {y : Fin l → Point 2} {c : ℝ}

theorem readout_of_uniform
    (hu : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (p : Fin k → Point 2) (q : Fin l → Point 2), Function.Injective (Sum.elim p q) →
        (∀ i, dist (p i) (x i) < δ) → (∀ j, dist (q j) (y j) < δ) →
          dist (kernel U ν z p q) c < ε) :
    Readout U ν z (List.ofFn x) (List.ofFn y) c := by
  intro ε hε
  obtain ⟨δ,hδ,hv⟩ := hu ε hε
  refine ⟨δ,hδ,fun P N hi hP hN => ?_⟩
  obtain ⟨p,rfl,hp⟩ := hP.tuple
  obtain ⟨q,rfl,hq⟩ := hN.tuple
  rw [list_ofFn, ← Real.dist_eq]
  exact (hv p q (nodup_ofFn_append.mp hi) hp hq).le

theorem Readout.tendsto_kernel (hr : Readout U ν z (List.ofFn x) (List.ofFn y) c)
    {α : Type*} {L : Filter α} {p : α → Fin k → Point 2} {q : α → Fin l → Point 2}
    (hi : ∀ᶠ a in L, Function.Injective (Sum.elim (p a) (q a)))
    (hp : ∀ i, Tendsto (fun a => p a i) L (𝓝 (x i)))
    (hq : ∀ j, Tendsto (fun a => q a j) L (𝓝 (y j))) :
    Tendsto (fun a => kernel U ν z (p a) (q a)) L (𝓝 c) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hv⟩ := hr _ (half_pos hε)
  filter_upwards [hi, eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hp i) δ hδ,
    eventually_all.mpr fun j => Metric.tendsto_nhds.mp (hq j) δ hδ] with a ha hpa hqa
  have hh := hv _ _ (nodup_ofFn_append.mpr ha) (close_ofFn.mpr hpa) (close_ofFn.mpr hqa)
  rw [list_ofFn, ← Real.dist_eq] at hh
  exact hh.trans_lt (half_lt_self hε)

theorem readout_iff : Readout U ν z (List.ofFn x) (List.ofFn y) c ↔
    ∀ (p : ℕ → Fin k → Point 2) (q : ℕ → Fin l → Point 2),
      (∀ n, Function.Injective (Sum.elim (p n) (q n))) →
      (∀ i, Tendsto (fun n => p n i) atTop (𝓝 (x i))) →
      (∀ j, Tendsto (fun n => q n j) atTop (𝓝 (y j))) →
      Tendsto (fun n => kernel U ν z (p n) (q n)) atTop (𝓝 c) := by
  refine ⟨fun hr p q hi hp hq => hr.tendsto_kernel (Eventually.of_forall hi) hp hq, ?_⟩
  intro hl
  apply readout_of_uniform
  intro ε hε
  by_contra! bad
  choose p q hi hp hq he using fun n => bad _ (Rotation.radius_pos n)
  have ht := hl p q hi
    (fun i => tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hp n i).le) Rotation.radius_tendsto))
    (fun j => tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hq n j).le) Rotation.radius_tendsto))
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact (he n).not_gt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
