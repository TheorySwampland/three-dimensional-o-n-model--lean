module

public import UniqueCFT.Entropy.Loop.Deficit

/-! Align the moving endpoints before comparing two arc lengths.
The swept tubes are then nested on the same lattice, including the
convention for simultaneous arrivals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

variable {S : Finset Sweep.Site → ℝ} {d r M u v : ℝ}

theorem trace_turn (d r u v z : ℝ) :
    rotation (Circle.exp (v-u)) (tracePoint d r u z) = tracePoint d r v z := by
  rw [tracePoint,tracePoint,ArcLoop.turn,← add_assoc,sub_add_cancel]

theorem nested (h : Gap d r) (hu : u ∈ Icc 0 (π/2)) (hv : v ∈ Icc 0 (π/2))
    (hle : u ≤ v) (a : Circle) (φ : ℝ) :
    observed d r false a (tracePoint d r u (capRadius d r φ)) ⊆
      observed d r false (Circle.exp (v-u)*a) (tracePoint d r v (capRadius d r φ)) := by
  intro i hi
  rw [mem_observed,h.cap_clock hu,h.past_iff hu] at hi
  rw [mem_observed,h.cap_clock hv,h.past_iff hv]
  refine ⟨hi.1,?_⟩
  have hh := (rotated d r 0 u (v-u) _).mp hi.2
  rw [add_zero,sub_add_cancel,map_add,trace_turn] at hh
  have hx : rotation (Circle.exp (v-u)) (rotation a (embed i)) =
      rotation (Circle.exp (v-u)*a) (embed i) := by
    simp only [rotation_apply,Circle.coe_mul,mul_assoc]
  rw [hx] at hh
  exact ArcLoop.mono (sub_nonneg.mpr hle) le_rfl hh

private theorem integrable (hm : SiteBound S M) (d r : ℝ) (z : ℂ) :
    Integrable (fun a => score S d r false a z) orientation := by
  have hp : Measurable (fun a : Circle => (a,z)) := measurable_id.prodMk measurable_const
  have hg : Measurable (fun a => score S d r false a z) := by
    simpa only [Function.comp_def,Function.uncurry] using (measurable_score S d r false).comp hp
  exact Integrable.of_bound hg.aestronglyMeasurable M (.of_forall fun _ => by
    rw [Real.norm_eq_abs]; exact score_bound hm _ _ _ _ _)

theorem angular_anti (h : Gap d r) (hs : Submodular S) (hm : SiteBound S M)
    (hu : u ∈ Icc 0 (π/2)) (hv : v ∈ Icc 0 (π/2)) (hle : u ≤ v) (φ : ℝ) :
    angular S d r v φ ≤ angular S d r u φ := by
  let z := tracePoint d r v (capRadius d r (π-φ))
  let b := Circle.exp (v-u)
  have hb : Integrable (fun a => score S d r false (b*a) z) orientation := by
    have hma := (measurable_score S d r false).comp
      ((measurable_const.mul measurable_id).prodMk measurable_const :
        Measurable (fun a => (b*a,z)))
    exact Integrable.of_bound hma.aestronglyMeasurable M (.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact score_bound hm _ _ _ _ _)
  rw [angular,angular,pressure,pressure,
    ← integral_mul_left_eq_self (fun a => score S d r false a z) b]
  apply integral_mono hb (integrable hm _ _ _)
  intro a
  exact hs.increment_antitone (nested h hu hv hle a (π-φ)) (by
    rw [mem_observed]; exact fun h₀ => h₀.1 rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
