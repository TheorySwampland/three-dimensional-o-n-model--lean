module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Collision.Approx

/-! The limit along all shrinking windows yields uniform control over
every nearby separated configuration, even if the limiting positions
coincide. When the limiting positions are distinct this is ordinary
joint continuity of the point kernel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical Filter QFTInfra.Foundation
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2}
    {α : Type*} {L : Filter α} {X : α → Fin k → Point 2} {Y : α → Fin l → Point 2}
    {v ε : ℝ}

theorem kernel_uniform_of_windows (h : Input ν S z μ Δ)
    (hl : ∀ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) → (∀ i, Concentrates (g i) (y i)) →
      Tendsto (fun n => moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        atTop (𝓝 (v : ℂ)))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (u : Fin k → Point 2) (w : Fin l → Point 2),
      Function.Injective (Sum.elim u w) →
      (∀ i, dist (u i) (x i) < δ) → (∀ i, dist (w i) (y i) < δ) →
      dist (kernel ν z u w) v < ε := by
  by_contra! hbad
  choose U W hi hx hy he using fun n => hbad _ (Rotation.radius_pos n)
  have hU (i) : Tendsto (fun n => U n i) atTop (𝓝 (x i)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hx n i).le) Rotation.radius_tendsto)
  have hW (i) : Tendsto (fun n => W n i) atTop (𝓝 (y i)) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (hy n i).le) Rotation.radius_tendsto)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (kernel_seq_of_windows h hl hi hU hW) ε hε).exists
  exact (he n).not_gt hn

theorem tendsto_kernel_of_windows (h : Input ν S z μ Δ)
    (hl : ∀ (f : Fin k → ℕ → RealTest) (g : Fin l → ℕ → RealTest),
      (∀ i, Concentrates (f i) (x i)) → (∀ i, Concentrates (g i) (y i)) →
      Tendsto (fun n => moment μ (List.ofFn fun i => f i n) (List.ofFn fun i => g i n))
        atTop (𝓝 (v : ℂ)))
    (hi : ∀ᶠ a in L, Function.Injective (Sum.elim (X a) (Y a)))
    (hx : ∀ i, Tendsto (fun a => X a i) L (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun a => Y a i) L (𝓝 (y i))) :
    Tendsto (fun a => kernel ν z (X a) (Y a)) L (𝓝 v) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := kernel_uniform_of_windows h hl hε
  filter_upwards [hi,eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hx i) δ hδ,
    eventually_all.mpr fun i => Metric.tendsto_nhds.mp (hy i) δ hδ] with a ha hX hY
  exact hb _ _ ha hX hY

/-- Distinct limiting positions ensure eventual separation, without
requiring a uniform lower bound on the gaps as an extra hypothesis. -/
theorem eventually_injective {ι : Type} [Finite ι] {u : ι → Point 2}
    {U : α → ι → Point 2} (hi : Function.Injective u)
    (hu : ∀ i, Tendsto (fun a => U a i) L (𝓝 (u i))) :
    ∀ᶠ a in L, Function.Injective (U a) := by
  change ∀ᶠ a in L, ∀ i j, U a i = U a j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases hij : i = j
  · exact Eventually.of_forall fun _ _ => hij
  exact (((hu i).sub (hu j)).eventually_ne (sub_ne_zero.mpr (hi.ne hij))).mono
    fun _ h he => (h (sub_eq_zero.mpr he)).elim

theorem tendsto_kernel (h : Input ν S z μ Δ) (hi : Function.Injective (Sum.elim x y))
    (hx : ∀ i, Tendsto (fun a => X a i) L (𝓝 (x i)))
    (hy : ∀ i, Tendsto (fun a => Y a i) L (𝓝 (y i))) :
    Tendsto (fun a => kernel ν z (X a) (Y a)) L (𝓝 (kernel ν z x y)) := by
  refine tendsto_kernel_of_windows h
    (fun _ _ hf hg => tendsto_moment_of_concentrates h hi hf hg) ?_ hx hy
  apply eventually_injective hi
  rintro (i|i)
  · exact hx i
  · exact hy i

theorem continuousAt_kernel (h : Input ν S z μ Δ) (hi : Function.Injective (Sum.elim x y)) :
    ContinuousAt (fun p : (Fin k → Point 2) × (Fin l → Point 2) => kernel ν z p.1 p.2) (x,y) :=
  tendsto_kernel h hi (X := Prod.fst) (Y := Prod.snd)
    (fun i => ((continuous_apply i).comp continuous_fst).tendsto _)
    (fun i => ((continuous_apply i).comp continuous_snd).tendsto _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
