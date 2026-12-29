module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Strip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Heat
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Level.Strong
import Mathlib.Tactic.Ring

/-! The bulk shift of a thin lattice strip converges to the physical translation
of its realized field reading. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror

open Critical Scaling Strong Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics (shift)
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Separation.Transfer (Square)
open Transport (embed embedded)
open Selection.Letter.Packet.Field.Annulus (move)
open scoped Topology RealInnerProductSpace

private theorem reading_distance {Ω : Type*} [MeasurableSpace Ω] {τ : Measure Ω}
    {u v : Lp ℝ 2 τ} {F H : Ω → ℝ}
    (hu : ⇑u =ᵐ[τ] F) (hv : ⇑v =ᵐ[τ] H) :
    dist u v = Real.sqrt (∫ ω, |F ω - H ω| ^ 2 ∂τ) := by
  calc
    dist u v = Real.sqrt (dist u v ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ = _ := by
      congr 1
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub u v, hu, hv] with ω he hF hH
      simp only [he, Pi.sub_apply, hF, hH, Real.inner_apply]
      rw [sq_abs, sq]

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {K : Set ℂ}

set_option maxHeartbeats 1200000 in
/-- The distance to the translated strip has its lattice limit at each positive
time, and the limiting distance vanishes as the time decreases to zero. -/
theorem displacement
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (A : Strip a K) (x : Lp ℝ 2 μ.toMeasure)
    (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (t : ℕ → ℝ) (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) :
    ∃ f : ℝ → ℝ, Tendsto f (𝓝[>] 0) (𝓝 0) ∧ ∀ s : ℝ, 0 < s →
      Tendsto (fun n => Real.sqrt (∫ σ,
        |A.F n σ - A.F n (shift (Pi.single 0 ((4 * Light.Plane.count t s n + A.w n : ℕ) : ℤ)) σ)| ^ 2
          ∂ν.toMeasure)) U (𝓝 (f s)) := by
  let v (s : ℝ) : Point 2 := Pi.single 0 (2 * s)
  let hm := stationary hν hS ha hl
  let Y (s : ℝ) := embed (hm (v s)) x
  let f (s : ℝ) := dist x (Y s)
  refine ⟨f, ?_, fun s hs => ?_⟩
  · have h0 : Tendsto f (𝓝 0) (𝓝 0) := by
      apply tendsto_iff_seq_tendsto.mpr
      intro s hs
      have hv : Tendsto (fun n => v (s n)) atTop (𝓝 0) := by
        apply tendsto_pi_nhds.mpr
        intro j
        by_cases hj : j = 0
        · subst j
          simpa only [v, Pi.single_eq_same, Pi.zero_apply, mul_zero] using hs.const_mul 2
        simp [v, Pi.single_eq_of_ne hj]
      have ht := (tendsto_const_nhds (x := x)).dist (Level.strong hm hv x)
      change Tendsto (fun n => dist x (embed (hm (v (s n))) x)) atTop (𝓝 0)
      simpa only [dist_self] using ht
    exact h0.mono_left nhdsWithin_le_nhds
  let m (n : ℕ) : ℕ := 4 * Light.Plane.count t s n + A.w n
  let b (n : ℕ) : Site := Pi.single 0 (m n : ℤ)
  have hw : Tendsto (fun n => (a n).val * (A.w n : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_comm] using A.height
  have htime : Tendsto (fun n => (a n).val * (m n : ℝ)) atTop (𝓝 (2 * s)) := by
    have h := ((Embedding.duration ht he hs).const_mul 2).add hw
    rw [add_zero] at h
    refine h.congr fun n => ?_
    simp only [m, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hv : Tendsto (fun n => location (a n) (b n)) atTop (𝓝 (v s)) :=
    Embedding.time_position htime
  let q := Embedding.shifted r hν hS ha hl hv
  have hF (n : ℕ) : MemLp (A.F n) 2 ν.toMeasure :=
    MemLp.of_bound (A.measurable n).aestronglyMeasurable 1
      (.of_forall fun σ => (Real.norm_eq_abs (A.F n σ)).trans_le (A.bound n σ))
  let u (n : ℕ) := (hF n).toLp (A.F n)
  have hbase : Tendsto (fun n => embed (r.mesh n) (u n)) atTop (𝓝 (embed r.field x)) :=
    (Transport.tendsto_iff (fun n => embedded (r.mesh n) (hF n).coeFn_toLp)
      (Lp.coeFn_compMeasurePreserving x r.field)).mpr hA
  have hshift := Embedding.relocate_real r q hbase
  have hfield : embed q.field x = embed r.field (Y s) := by
    apply Lp.ext
    exact (Lp.coeFn_compMeasurePreserving x q.field).trans
      (embedded r.field (Lp.coeFn_compMeasurePreserving x (hm (v s)))).symm
  rw [hfield] at hshift
  have hlimit := hbase.dist hshift
  rw [(embed r.field).dist_map] at hlimit
  refine (hlimit.mono_left hu).congr fun n => ?_
  calc
    _ = Real.sqrt (∫ ξ, |A.F n (π n ξ) - A.F n (shift (b n) (π n ξ))| ^ 2 ∂ρ) :=
      reading_distance (embedded (r.mesh n) (hF n).coeFn_toLp)
        (embedded (q.mesh n) (hF n).coeFn_toLp)
    _ = _ := by
      congr 1
      have hmeas : Measurable (fun σ => |A.F n σ - A.F n (shift (b n) σ)| ^ 2) :=
        ((A.measurable n).sub ((A.measurable n).comp
          (Thermal.Bond.shift_preserves hν (b n)).measurable)).abs.pow_const 2
      rw [← (r.mesh n).map_eq]
      exact (integral_map (r.mesh n).measurable.aemeasurable hmeas.aestronglyMeasurable).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Mirror
end
