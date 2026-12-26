module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Limit.Mass
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Removal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Average
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Uniform
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot.Value
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique.Bound

/-! Point readings at separated centers. For a fixed accuracy first
shrink the permitted supports. With any one such family kept fixed,
the continuum moment approximates all sufficiently fine readings.
Only after this lattice limit do the windows vary independently. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot

open Critical Filter NonGaussian QFTInfra.Foundation
open Harmonic.Magnetic (mesh)
open Harmonic.Spatial (Lift lift_index)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {k l : ℕ} {x : Fin k → Point 2} {y : Fin l → Point 2} {ε : ℝ}

theorem close_canonical (h : Input ν S z μ Δ) (hi : Function.Injective (Sum.elim x y))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Fin k → RealTest) (g : Fin l → RealTest),
      (∀ i, IsUnitBumpAt (f i) (x i) δ) → (∀ i, IsUnitBumpAt (g i) (y i) δ) →
      ∀ᶠ n in atTop, dist (canonical ν z x y n) (moment μ (List.ofFn f) (List.ofFn g)).re < ε := by
  obtain ⟨δ,_,hδ,_,hu⟩ := uniform h.toRegular (simple_signs k l) hi (half_pos hε)
  refine ⟨δ,hδ,fun f g hf hg => close_of_average h hf hg hε _ ?_⟩
  filter_upwards [hu] with n hn
  refine average ν h.raw z (mesh n) hf hg (fun u v hx hy => ?_)
  rw [← value_sum]
  refine (hn (Sum.elim u v) ?_).2
  rintro (i|i)
  · exact hx i
  exact hy i

/-- The canonical sequence converges without extraction. -/
theorem tendsto_canonical (h : Input ν S z μ Δ) (hi : Function.Injective (Sum.elim x y)) :
    Tendsto (canonical ν z x y) atTop (𝓝 (kernel ν z x y)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := close_canonical h hi (half_pos hε)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hb _ _
    (fun i => isUnitBumpAt_unitBumpTest (x i) δ hδ)
    (fun i => isUnitBumpAt_unitBumpTest (y i) δ hδ))
  refine ⟨N,fun m hm n hn => ?_⟩
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add (hN m hm) (hN n hn)).trans_eq (add_halves ε))

/-- The same limit for any representatives tending to the given centers. -/
theorem tendsto_read (h : Input ν S z μ Δ) (hi : Function.Injective (Sum.elim x y))
    {α : Type*} {F : Filter α} {v : α → ℕ} (hv : Tendsto v F atTop)
    {u : α → Fin k ⊕ Fin l → Site} (hu : Lift F v u (Sum.elim x y)) :
    Tendsto (fun a => read ν z (signs k l) (v a) (u a)) F (𝓝 (kernel ν z x y)) := by
  have hs := Motion.rigid (motion h.toRegular (simple_signs k l)) hv hi hu
    (lift_index hv (Sum.elim x y))
  simpa only [canonical,Function.comp_def,sub_add_cancel,zero_add] using
    hs.add ((tendsto_canonical h hi).comp hv)

private theorem windows {f : Fin k → RealTest} {δ : ℝ}
    (hf : ∀ i, IsUnitBumpAt (f i) (x i) δ) : Windows (List.ofFn f) := by
  intro u hu
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
  exact ⟨(hf i).hasCompactSupport,(hf i).nonneg⟩

/-- Uniform in the profile, provided every bump is supported in its
own prescribed neighborhood. The charges need not be balanced. -/
theorem close_kernel (h : Input ν S z μ Δ) (hi : Function.Injective (Sum.elim x y))
    (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (f : Fin k → RealTest) (g : Fin l → RealTest),
      (∀ i, IsUnitBumpAt (f i) (x i) δ) → (∀ i, IsUnitBumpAt (g i) (y i) δ) →
      dist (moment μ (List.ofFn f) (List.ofFn g)) (kernel ν z x y : ℂ) < ε := by
  obtain ⟨δ,hδ,hb⟩ := close_canonical h hi (half_pos hε)
  refine ⟨δ,hδ,fun f g hf hg => ?_⟩
  have hd : dist (kernel ν z x y) (moment μ (List.ofFn f) (List.ofFn g)).re ≤ ε/2 :=
    le_of_tendsto ((tendsto_canonical h hi).dist tendsto_const_nhds)
      ((hb f g hf hg).mono fun _ hh => hh.le)
  rw [h.moment_real (windows hf) (windows hg),dist_comm,dist_eq_norm,← Complex.ofReal_sub,
    Complex.norm_real,← dist_eq_norm]
  exact hd.trans_lt (half_lt_self hε)

theorem tendsto_moment_of_concentrates (h : Input ν S z μ Δ)
    (hi : Function.Injective (Sum.elim x y))
    {f : Fin k → ℕ → RealTest} {g : Fin l → ℕ → RealTest}
    (hf : ∀ i, Concentrates (f i) (x i)) (hg : ∀ i, Concentrates (g i) (y i)) :
    Tendsto (fun j => moment μ (List.ofFn fun i => f i j) (List.ofFn fun i => g i j))
      atTop (𝓝 (kernel ν z x y : ℂ)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,hb⟩ := close_kernel h hi hε
  filter_upwards [eventually_all.mpr fun i => (hf i).eventually_bump hδ,
    eventually_all.mpr fun i => (hg i).eventually_bump hδ] with j hj hj'
  exact hb _ _ hj hj'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Spot
