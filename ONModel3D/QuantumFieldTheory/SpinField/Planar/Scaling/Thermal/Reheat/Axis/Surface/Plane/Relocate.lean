module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Mean-square convergence survives a change of the common
realization. Both couplings have the same marginal on each row,
although the marginal is allowed to vary between rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open scoped Topology InnerProductSpace

open Critical QFTInfra.Foundation
open Recovery.Separation.Transfer (Square)

open Recovery.Plane
open Recovery.Plane.Transport (embedded)

variable {Ξ Ξ' Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ξ'] [MeasurableSpace Ω]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {τ : Measure Ξ'} [IsProbabilityMeasure τ]
    {ν : ℕ → Measure Ω} [∀ n, IsProbabilityMeasure (ν n)]
    {μ : FieldLaw 2} {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {F : ℕ → Ω → Field 2}
    {π' : ℕ → Ξ' → Ω} {G' : Ξ' → Field 2}
    (r : Coupling ρ ν μ π G F) (r' : Coupling τ ν μ π' G' F)

theorem relocate_real {u : ∀ n, Lp ℝ 2 (ν n)} {x : Lp ℝ 2 μ.toMeasure}
    (hu : Tendsto (fun n => Transport.embed (r.mesh n) (u n)) atTop (𝓝 (Transport.embed r.field x))) :
    Tendsto (fun n => Transport.embed (r'.mesh n) (u n)) atTop (𝓝 (Transport.embed r'.field x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/5 := by positivity
  obtain ⟨y,hy,⟨Y,hY,he⟩⟩ := Metric.dense_iff.mp (Transport.total μ) x (ε/5) hd
  let v n := (hY.memLp_comp (ν n) (r.measurable n)).toLp _
  have h₁ : Tendsto (fun n => Transport.embed (r.mesh n) (v n)) atTop (𝓝 (Transport.embed r.field y)) :=
    (Transport.tendsto_iff
      (fun n => embedded (r.mesh n) (hY.memLp_comp (ν n) (r.measurable n)).coeFn_toLp)
      (embedded r.field he)).mpr (r.square hY)
  have h₂ : Tendsto (fun n => Transport.embed (r'.mesh n) (v n)) atTop (𝓝 (Transport.embed r'.field y)) :=
    (Transport.tendsto_iff
      (fun n => embedded (r'.mesh n) (hY.memLp_comp (ν n) (r.measurable n)).coeFn_toLp)
      (embedded r'.field he)).mpr (r'.square hY)

  have hxy : dist y x < ε / 5 := hy
  have ht := hu.dist h₁
  simp only [LinearIsometry.dist_map] at ht
  filter_upwards [ht.eventually_lt_const (show dist x y < ε/5 by rwa [dist_comm]),
    Metric.tendsto_nhds.mp h₂ _ hd] with n hn hm
  refine (dist_triangle4 _ (Transport.embed (r'.mesh n) (v n)) (Transport.embed r'.field y) _).trans_lt ?_
  rw [LinearIsometry.dist_map,LinearIsometry.dist_map]
  linarith only [hn,hm,hxy,hε]

include r r' in
theorem relocate_square {Z : ℕ → Ω → ℝ} {X : Field 2 → ℝ}
    (hz : ∀ n, MemLp (Z n) 2 (ν n)) (hx : MemLp X 2 μ.toMeasure)
    (hs : Square ρ (fun n => Z n ∘ π n) (X ∘ G)) :
    Square τ (fun n => Z n ∘ π' n) (X ∘ G') := by
  refine (Transport.tendsto_iff
    (fun n => embedded (r'.mesh n) (hz n).coeFn_toLp)
    (embedded r'.field hx.coeFn_toLp)).mp ?_
  exact relocate_real r r' ((Transport.tendsto_iff
    (fun n => embedded (r.mesh n) (hz n).coeFn_toLp)
    (embedded r.field hx.coeFn_toLp)).mpr hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
