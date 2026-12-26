module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Kernel.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Collision.Continuity
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.List.Limit

/-! Recover separated values on the selected mesh tail by moving
windows. At a two-center collision the limiting value is the reading
at the given displacement, prior to any assertion of scale invariance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
    {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2}

theorem approximating_windows_on (h : Snapshot ν S z μ U)
    {X : ℕ → Fin k → Point 2} {Y : ℕ → Fin l → Point 2}
    (hi : ∀ n, Function.Injective (Sum.elim (X n) (Y n)))
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun n => Y n i) atTop (𝓝 (y i))) :
    ∃ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) ∧ (∀ i, Concentrates (g i) (y i)) ∧
      Tendsto (fun n => dist (moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        (kernel U ν z (X n) (Y n) : ℂ)) atTop (𝓝 0) := by
  choose δ hδ hc using fun n => close_kernel_on h (hi n) (Rotation.radius_pos n)
  let r := fun n => min (δ n) (Rotation.radius n)
  have hr (n) : 0 < r n := lt_min (hδ n) (Rotation.radius_pos n)
  have ht : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) (fun n => min_le_right _ _) Rotation.radius_tendsto
  let bump (a : Point 2) (n : ℕ) := unitBumpTest a (r n) (hr n)
  have hb (a : Point 2) (n : ℕ) : IsUnitBumpAt (bump a n) a (r n) :=
    isUnitBumpAt_unitBumpTest a _ _
  refine ⟨fun i n => bump (X n i) n,fun i n => bump (Y n i) n,
    fun i => Spot.concentrates_of_moving_bumps (hx i) ht (fun n => hb _ _),
    fun i => Spot.concentrates_of_moving_bumps (hy i) ht (fun n => hb _ _),?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) Rotation.radius_tendsto
  exact (hc n _ _ (fun i => (hb (X n i) n).mono (min_le_left _ _))
    (fun i => (hb (Y n i) n).mono (min_le_left _ _))).le

theorem readout_of_windows_on (h : Snapshot ν S z μ U) {v : ℝ}
    (hl : ∀ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) → (∀ i, Concentrates (g i) (y i)) →
      Tendsto (fun n => moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        atTop (𝓝 (v : ℂ))) :
    Readout U ν z (List.ofFn x) (List.ofFn y) v := by
  refine readout_iff.mpr fun _ _ hi hx hy => ?_
  obtain ⟨f,g,hf,hg,ht⟩ := approximating_windows_on h hi hx hy
  exact (Complex.continuous_re.tendsto _).comp ((hl f g hf hg).congr_dist ht)

private theorem distinct_on (h : Snapshot ν S z μ U) (hi : Function.Injective (Sum.elim x y)) :
    Readout U ν z (List.ofFn x) (List.ofFn y) (kernel U ν z x y) :=
  readout_of_windows_on h fun _ _ hf hg => tendsto_moment_of_concentrates_on h hi hf hg

theorem tendsto_kernel_on (h : Snapshot ν S z μ U) (hi : Function.Injective (Sum.elim x y))
    {α : Type*} {L : Filter α} {X : α → Fin k → Point 2} {Y : α → Fin l → Point 2}
    (hx : ∀ i, Tendsto (fun a => X a i) L (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun a => Y a i) L (𝓝 (y i))) :
    Tendsto (fun a => kernel U ν z (X a) (Y a)) L (𝓝 (kernel U ν z x y)) := by
  refine (distinct_on h hi).tendsto_kernel ?_ hx hy
  apply Spot.eventually_injective hi
  rintro (i|i)
  · exact hx i
  exact hy i

theorem readout_of_nodup_on (h : Snapshot ν S z μ U) {X Y : List (Point 2)}
    (hi : (X ++ Y).Nodup) : Readout U ν z X Y (list U ν z X Y) := by
  simpa only [List.ofFn_get, list] using distinct_on h (Spot.injective_iff.mpr hi)

theorem readout_collision_on (h : Snapshot ν S z μ U) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    Readout U ν z (List.replicate k x) (List.replicate k y) (reading μ k x y) := by
  rw [← List.ofFn_const, ← List.ofFn_const]
  exact readout_of_windows_on h (h.mixed_reading k hxy)

theorem approximating_windows (h : Sample ν S z μ Δ U)
    {X : ℕ → Fin k → Point 2} {Y : ℕ → Fin l → Point 2}
    (hi : ∀ n, Function.Injective (Sum.elim (X n) (Y n)))
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun n => Y n i) atTop (𝓝 (y i))) :
    ∃ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) ∧ (∀ i, Concentrates (g i) (y i)) ∧
      Tendsto (fun n => dist (moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        (kernel U ν z (X n) (Y n) : ℂ)) atTop (𝓝 0) :=
  approximating_windows_on h.snapshot hi hx hy

theorem readout_of_windows (h : Sample ν S z μ Δ U) {v : ℝ}
    (hl : ∀ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) → (∀ i, Concentrates (g i) (y i)) →
      Tendsto (fun n => moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        atTop (𝓝 (v : ℂ))) :
    Readout U ν z (List.ofFn x) (List.ofFn y) v :=
  readout_of_windows_on h.snapshot hl

theorem tendsto_kernel (h : Sample ν S z μ Δ U) (hi : Function.Injective (Sum.elim x y))
    {α : Type*} {L : Filter α} {X : α → Fin k → Point 2} {Y : α → Fin l → Point 2}
    (hx : ∀ i, Tendsto (fun a => X a i) L (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun a => Y a i) L (𝓝 (y i))) :
    Tendsto (fun a => kernel U ν z (X a) (Y a)) L (𝓝 (kernel U ν z x y)) :=
  tendsto_kernel_on h.snapshot hi hx hy

theorem readout_of_nodup (h : Sample ν S z μ Δ U) {X Y : List (Point 2)}
    (hi : (X ++ Y).Nodup) : Readout U ν z X Y (list U ν z X Y) :=
  readout_of_nodup_on h.snapshot hi

theorem readout_collision (h : Sample ν S z μ Δ U) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    Readout U ν z (List.replicate k x) (List.replicate k y) (reading μ k x y) :=
  readout_collision_on h.snapshot k hxy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
