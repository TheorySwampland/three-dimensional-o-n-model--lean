module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound

/-! Approximate a sequence of separated configurations by windows whose
radii may depend on the entire configuration at each index. The limiting
configuration can have arbitrary coincidences. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2}
    {X : ℕ → Fin k → Point 2} {Y : ℕ → Fin l → Point 2}

theorem concentrates_of_moving_bumps {u : ℕ → Point 2} {a : Point 2}
    {r : ℕ → ℝ} {f : ℕ → RealTest} (hu : Tendsto u atTop (𝓝 a))
    (hr : Tendsto r atTop (𝓝 0)) (hf : ∀ n, IsUnitBumpAt (f n) (u n) (r n)) :
    Concentrates f a := by
  have ht : Tendsto (fun n => dist (u n) a + r n) atTop (𝓝 0) := by
    simpa only [dist_self,zero_add] using
      (hu.dist (tendsto_const_nhds (x := a))).add hr
  exact Split.concentrates_of_bumps ht fun n => Rotation.recenter (hf n) le_rfl

/-- For the nth configuration the radius is chosen only after taking
its lattice limit. No uniformity in the minimum separation is needed. -/
theorem approximating_windows (h : Input ν S z μ Δ)
    (hi : ∀ n, Function.Injective (Sum.elim (X n) (Y n)))
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun n => Y n i) atTop (𝓝 (y i))) :
    ∃ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) ∧ (∀ i, Concentrates (g i) (y i)) ∧
      Tendsto (fun n => dist (moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        (kernel ν z (X n) (Y n) : ℂ)) atTop (𝓝 0) := by
  choose δ hδ hc using fun n => close_kernel h (hi n) (Rotation.radius_pos n)
  let r := fun n => min (δ n) (Rotation.radius n)
  have hr (n) : 0 < r n := lt_min (hδ n) (Rotation.radius_pos n)
  have ht : Tendsto r atTop (𝓝 0) :=
    squeeze_zero (fun n => (hr n).le) (fun n => min_le_right _ _) Rotation.radius_tendsto
  let bump (a : Point 2) (n : ℕ) := unitBumpTest a (r n) (hr n)
  have hb (a : Point 2) (n : ℕ) : IsUnitBumpAt (bump a n) a (r n) :=
    isUnitBumpAt_unitBumpTest a _ _
  refine ⟨fun i n => bump (X n i) n,fun i n => bump (Y n i) n,
    fun i => concentrates_of_moving_bumps (hx i) ht (fun n => hb _ _),
    fun i => concentrates_of_moving_bumps (hy i) ht (fun n => hb _ _),?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) Rotation.radius_tendsto
  exact (hc n _ _ (fun i => (hb (X n i) n).mono (min_le_left _ _))
    (fun i => (hb (Y n i) n).mono (min_le_left _ _))).le

/-- A limit valid for arbitrary positive, unit-mass shrinking windows
also holds for point readings along moving configurations. -/
theorem kernel_seq_of_windows (h : Input ν S z μ Δ) {v : ℝ}
    (hl : ∀ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) → (∀ i, Concentrates (g i) (y i)) →
      Tendsto (fun n => moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        atTop (𝓝 (v : ℂ)))
    (hi : ∀ n, Function.Injective (Sum.elim (X n) (Y n)))
    (hx : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun n => Y n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => kernel ν z (X n) (Y n)) atTop (𝓝 v) := by
  obtain ⟨f,g,hf,hg,ht⟩ := approximating_windows h hi hx hy
  exact (Complex.continuous_re.tendsto _).comp ((hl f g hf hg).congr_dist ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
