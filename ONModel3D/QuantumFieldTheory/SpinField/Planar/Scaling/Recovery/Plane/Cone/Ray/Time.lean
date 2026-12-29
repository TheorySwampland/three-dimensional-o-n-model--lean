module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Time

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray

open Filter MeasureTheory
open Scaling.Equator.Loop.Time
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

/-- At zero, the positive heat evolution converges strongly to the identity. -/
theorem time_limit (x : Light.Plane.Hilbert hν hv ht) :
    Tendsto (fun s : ℝ => Light.Plane.time hν hv ht ((s:ℂ)*Complex.I) x) (𝓝[>] 0) (𝓝 x) := by
  have hline : Tendsto (fun s : ℝ => (s : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : ContinuousAt (fun s : ℝ => (s : ℂ) * Complex.I) 0 := by fun_prop
      simpa only [Complex.ofReal_zero,zero_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa using (show (0 : ℝ) < s from hs).le
  have h := (Light.Plane.time_continuous hν hv ht x 0 (by simp)).tendsto.comp hline
  change Tendsto (fun s : ℝ => Light.Plane.time hν hv ht ((s:ℂ)*Complex.I) x)
    (𝓝[>] 0) (𝓝 (Light.Plane.time hν hv ht 0 x)) at h
  simpa only [Light.Plane.time_zero,one_apply_eq_self] using h

/-- A vector fixed at every real time is fixed throughout the closed
upper half-plane, in particular at every positive heat time. -/
theorem time_fix {x : Light.Plane.Hilbert hν hv ht}
    (hx : ∀ s : ℝ, Light.Plane.time hν hv ht s x = x) {z : ℂ} (hz : 0 ≤ z.im) :
    Light.Plane.time hν hv ht z x = x := by
  have hp (y : Light.Plane.Hilbert hν hv ht) :
      ⟪y,Light.Plane.time hν hv ht z x⟫_ℂ = ⟪y,x⟫_ℂ := by
    have hc : ContinuousOn (fun w => ⟪y,Light.Plane.time hν hv ht w x⟫_ℂ)
        {w : ℂ | 0 ≤ w.im} :=
      (innerSL ℂ y).continuous.comp_continuousOn (Light.Plane.time_continuous hν hv ht x)
    have hb (w : ℂ) (hw : 0 ≤ w.im) : ‖⟪y,Light.Plane.time hν hv ht w x⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ := by
      have hnorm : ‖Light.Plane.time hν hv ht w x‖ ≤ ‖x‖ :=
        ((Light.Plane.time hν hv ht w).le_opNorm x).trans
          (mul_le_of_le_one_left (norm_nonneg _) (Light.Plane.time_norm hν hv ht hw))
      exact (norm_inner_le_norm y _).trans (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _))
    exact Light.Sector.upper_unique (g := fun _ => ⟪y,x⟫_ℂ)
      (Light.Plane.time_holomorphic hν hv ht y x) (differentiableOn_const _) hc continuousOn_const
      hb (fun _ _ => le_rfl) (fun s => congrArg (inner ℂ y) (hx s)) hz
  let d := Light.Plane.time hν hv ht z x - x
  have hzero : ⟪d,d⟫_ℂ = 0 := by
    change ⟪d,Light.Plane.time hν hv ht z x - x⟫_ℂ = 0
    rw [inner_sub_right,hp,sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Ray
end
