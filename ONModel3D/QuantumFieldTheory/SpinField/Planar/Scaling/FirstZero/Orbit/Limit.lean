module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Index
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Limit.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique.Bound

/-! A bound on separated pairs controls the canonical readings on a
tail of the full mesh. The point value uses the chosen ultrafilter.
Probability bumps recover that value as their supports shrink, without
requiring a formula for the two-point function. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open NonGaussian.Harmonic.Magnetic (mesh)
open NonGaussian.Harmonic.Spatial (Lift lift_index unit_zero)
open Return (Tail)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ} {U : Tail}
  {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2} {δ ε : ℝ}

theorem close_of_average_on (h : Snapshot ν S z μ U) {f : Fin k → RealTest} {g : Fin l → RealTest}
    (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ) (hg : ∀ i, IsUnitBumpAt (g i) (y i) δ)
    (hε : 0 < ε) (c : ℕ → ℝ)
    (hb : ∀ᶠ n in (U.val : Filter ℕ),
      let m := (∏ i, gridMass (mesh n) (f i)) * ∏ i, gridMass (mesh n) (g i)
      |(moment (lawAt ν S z n) (List.ofFn f) (List.ofFn g)).re - c n * m| ≤ ε/2 * m) :
    ∀ᶠ n in (U.val : Filter ℕ), dist (c n) (moment μ (List.ofFn f) (List.ofFn g)).re < ε := by
  let m (n : ℕ) := (∏ i, gridMass (mesh n) (f i)) * ∏ i, gridMass (mesh n) (g i)
  let A (n : ℕ) := (moment (lawAt ν S z n) (List.ofFn f) (List.ofFn g)).re / m n
  have hm : Tendsto m (U.val : Filter ℕ) (𝓝 1) := by
    simpa only [one_mul] using
      ((Spot.mass_prod hf).mul (Spot.mass_prod hg)).mono_left U.property
  have hw := (Complex.continuous_re.tendsto _).comp (h.tendsto (List.ofFn f) (List.ofFn g))
  have ha : Tendsto A (U.val : Filter ℕ) (𝓝 (moment μ (List.ofFn f) (List.ofFn g)).re) := by
    simpa only [div_one] using! hw.div hm one_ne_zero
  filter_upwards [hb, hm.eventually_const_lt zero_lt_one,
    Metric.tendsto_nhds.mp ha _ (half_pos hε)] with n hn hp hd
  have hnear : dist (c n) (A n) ≤ ε/2 := by
    rw [dist_comm, Real.dist_eq, div_sub' hp.ne', mul_comm (m n), abs_div, abs_of_pos hp]
    exact (div_le_iff₀ hp).mpr hn
  exact (dist_triangle _ (A n) _).trans_lt
    ((add_lt_add_of_le_of_lt hnear hd).trans_eq (add_halves ε))

theorem close_canonical_on (h : Snapshot ν S z μ U) (hi : Function.Injective (Sum.elim x y))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Fin k → RealTest) (g : Fin l → RealTest),
      (∀ i, IsUnitBumpAt (f i) (x i) δ) → (∀ i, IsUnitBumpAt (g i) (y i) δ) →
      ∀ᶠ n in (U.val : Filter ℕ),
        dist (Spot.canonical ν z x y n) (moment μ (List.ofFn f) (List.ofFn g)).re < ε := by
  obtain ⟨δ,_,hδ,_,hu⟩ := Spot.uniform_on h.toSeparatedBound (Spot.simple_signs k l) hi (half_pos hε)
  refine ⟨δ,hδ,fun f g hf hg => close_of_average_on h hf hg hε _ ?_⟩
  filter_upwards [hu.filter_mono U.property] with n hn
  refine Spot.average ν h.raw z (mesh n) hf hg (fun u v hx hy => ?_)
  rw [← Spot.value_sum]
  refine (hn (Sum.elim u v) ?_).2
  rintro (i|i)
  · exact hx i
  exact hy i

theorem tendsto_canonical_on (h : Snapshot ν S z μ U) (hi : Function.Injective (Sum.elim x y)) :
    Tendsto (Spot.canonical ν z x y) (U.val : Filter ℕ) (𝓝 (kernel U ν z x y)) := by
  obtain ⟨δ,B,hδ,_,hb⟩ := Spot.uniform_bound_on h.toSeparatedBound hi
  refine Return.tendsto_limit (f := Spot.canonical ν z x y) (C := B) ?_ U
  filter_upwards [hb, (unit_zero tendsto_id).eventually_le_const hδ] with n hn ht
  exact hn _ (Spot.simple_signs k l) _ (fun i =>
    (rounded_dist (mesh n) (Sum.elim x y i)).trans ht)

theorem tendsto_read_on (h : Snapshot ν S z μ U) (hi : Function.Injective (Sum.elim x y))
    {α : Type*} {F : Filter α} {v : α → ℕ} (hv : Tendsto v F (U.val : Filter ℕ))
    {u : α → Fin k ⊕ Fin l → Site} (hu : Lift F v u (Sum.elim x y)) :
    Tendsto (fun a => Spot.read ν z (Spot.signs k l) (v a) (u a)) F (𝓝 (kernel U ν z x y)) := by
  have ht := hv.mono_right U.property
  have hs := Spot.Motion.rigid (Spot.motion_on h.toSeparatedBound (Spot.simple_signs k l)) ht hi hu
    (lift_index ht (Sum.elim x y))
  simpa only [Spot.canonical, Function.comp_def, sub_add_cancel, zero_add] using
    hs.add ((tendsto_canonical_on h hi).comp hv)

theorem close_kernel_on (h : Snapshot ν S z μ U) (hi : Function.Injective (Sum.elim x y))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Fin k → RealTest) (g : Fin l → RealTest),
      (∀ i, IsUnitBumpAt (f i) (x i) δ) → (∀ i, IsUnitBumpAt (g i) (y i) δ) →
      dist (moment μ (List.ofFn f) (List.ofFn g)) (kernel U ν z x y : ℂ) < ε := by
  obtain ⟨δ,hδ,hb⟩ := close_canonical_on h hi (half_pos hε)
  refine ⟨δ,hδ,fun f g hf hg => ?_⟩
  have hd : dist (kernel U ν z x y) (moment μ (List.ofFn f) (List.ofFn g)).re ≤ ε/2 :=
    le_of_tendsto ((tendsto_canonical_on h hi).dist tendsto_const_nhds)
      ((hb f g hf hg).mono fun _ hh => hh.le)
  let p (i : Fin k) : Label := ⟨f i,(hf i).hasCompactSupport,(hf i).nonneg⟩
  let q (i : Fin l) : Label := ⟨g i,(hg i).hasCompactSupport,(hg i).nonneg⟩
  have he : moment μ (List.ofFn f) (List.ofFn g) =
      ((moment μ (List.ofFn f) (List.ofFn g)).re : ℂ) := by
    simpa only [table,List.map_ofFn,Function.comp_def,p,q] using
      h.regular.stable.symmetric.real (List.ofFn p) (List.ofFn q)
  rw [he, dist_comm, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
  exact hd.trans_lt (half_lt_self hε)

theorem tendsto_moment_of_concentrates_on (h : Snapshot ν S z μ U)
    (hi : Function.Injective (Sum.elim x y))
    {f : Fin k → ℕ → RealTest} {g : Fin l → ℕ → RealTest}
    (hf : ∀ i, Concentrates (f i) (x i)) (hg : ∀ i, Concentrates (g i) (y i)) :
    Tendsto (fun j => moment μ (List.ofFn fun i => f i j) (List.ofFn fun i => g i j))
      atTop (𝓝 (kernel U ν z x y : ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := close_kernel_on h hi hε
  filter_upwards [eventually_all.mpr fun i => (hf i).eventually_bump hδ,
    eventually_all.mpr fun i => (hg i).eventually_bump hδ] with j hj hj'
  exact hb _ _ hj hj'

theorem close_of_average (h : Sample ν S z μ Δ U) {f : Fin k → RealTest} {g : Fin l → RealTest}
    (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ) (hg : ∀ i, IsUnitBumpAt (g i) (y i) δ)
    (hε : 0 < ε) (c : ℕ → ℝ)
    (hb : ∀ᶠ n in (U.val : Filter ℕ),
      let m := (∏ i, gridMass (mesh n) (f i)) * ∏ i, gridMass (mesh n) (g i)
      |(moment (lawAt ν S z n) (List.ofFn f) (List.ofFn g)).re - c n * m| ≤ ε/2 * m) :
    ∀ᶠ n in (U.val : Filter ℕ), dist (c n) (moment μ (List.ofFn f) (List.ofFn g)).re < ε :=
  close_of_average_on h.snapshot hf hg hε c hb

theorem close_canonical (h : Sample ν S z μ Δ U) (hi : Function.Injective (Sum.elim x y))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Fin k → RealTest) (g : Fin l → RealTest),
      (∀ i, IsUnitBumpAt (f i) (x i) δ) → (∀ i, IsUnitBumpAt (g i) (y i) δ) →
      ∀ᶠ n in (U.val : Filter ℕ),
        dist (Spot.canonical ν z x y n) (moment μ (List.ofFn f) (List.ofFn g)).re < ε :=
  close_canonical_on h.snapshot hi hε

theorem tendsto_canonical (h : Sample ν S z μ Δ U) (hi : Function.Injective (Sum.elim x y)) :
    Tendsto (Spot.canonical ν z x y) (U.val : Filter ℕ) (𝓝 (kernel U ν z x y)) :=
  tendsto_canonical_on h.snapshot hi

theorem tendsto_read (h : Sample ν S z μ Δ U) (hi : Function.Injective (Sum.elim x y))
    {α : Type*} {F : Filter α} {v : α → ℕ} (hv : Tendsto v F (U.val : Filter ℕ))
    {u : α → Fin k ⊕ Fin l → Site} (hu : Lift F v u (Sum.elim x y)) :
    Tendsto (fun a => Spot.read ν z (Spot.signs k l) (v a) (u a)) F (𝓝 (kernel U ν z x y)) :=
  tendsto_read_on h.snapshot hi hv hu

theorem close_kernel (h : Sample ν S z μ Δ U) (hi : Function.Injective (Sum.elim x y))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Fin k → RealTest) (g : Fin l → RealTest),
      (∀ i, IsUnitBumpAt (f i) (x i) δ) → (∀ i, IsUnitBumpAt (g i) (y i) δ) →
      dist (moment μ (List.ofFn f) (List.ofFn g)) (kernel U ν z x y : ℂ) < ε :=
  close_kernel_on h.snapshot hi hε

theorem tendsto_moment_of_concentrates (h : Sample ν S z μ Δ U)
    (hi : Function.Injective (Sum.elim x y))
    {f : Fin k → ℕ → RealTest} {g : Fin l → ℕ → RealTest}
    (hf : ∀ i, Concentrates (f i) (x i)) (hg : ∀ i, Concentrates (g i) (y i)) :
    Tendsto (fun j => moment μ (List.ofFn fun i => f i j) (List.ofFn fun i => g i j))
      atTop (𝓝 (kernel U ν z x y : ℂ)) :=
  tendsto_moment_of_concentrates_on h.snapshot hi hf hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
