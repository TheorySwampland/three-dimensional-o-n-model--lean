module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Laplace.Bracket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Vector
import Mathlib.Tactic.Linarith

/-! The upper exponential, including the time-zero half charge,
converges in the second norm on the actual coupling. The gap between
the upper and lower smooth partition functions vanishes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace

open Critical Filter MeasureTheory
open Real (exp)
open NonGaussian (betaChi)
open Equator.Prior.Volume (Config)
open Collision (UnitFn Window adjust)
open Planar.Recovery.Plane (Realization future)
open QFTInfra.Foundation (Point)
open Actual (source input_mem)
open scoped Topology

private theorem triangle {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {x y z w : Ω → ℝ}
    (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) (hz : MemLp z 2 μ) (hw : MemLp w 2 μ) :
    (∫ σ, (x σ - w σ)^2 ∂μ) ≤ 3 * ((∫ σ, (x σ - y σ)^2 ∂μ) +
      (∫ σ, (y σ - z σ)^2 ∂μ) + ∫ σ, (z σ - w σ)^2 ∂μ) := by
  have h₁ : Integrable (fun σ => (x σ - y σ)^2) μ := (hx.sub hy).integrable_sq
  have h₂ : Integrable (fun σ => (y σ - z σ)^2) μ := (hy.sub hz).integrable_sq
  have h₃ : Integrable (fun σ => (z σ - w σ)^2) μ := (hz.sub hw).integrable_sq
  have h₄ : Integrable (fun σ => (x σ-y σ)^2 + (y σ-z σ)^2) μ := h₁.add h₂
  rw [← integral_add h₁ h₂,← integral_add h₄ h₃,← integral_const_mul]
  refine integral_mono (hx.sub hw).integrable_sq ((h₄.add h₃).const_mul 3) fun σ => ?_
  linarith only [sq_nonneg (x σ-y σ-(y σ-z σ)),sq_nonneg (y σ-z σ-(z σ-w σ)),
    sq_nonneg (x σ-y σ-(z σ-w σ))]

theorem transport {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} {g : Ω → Ω'} (h : MeasurePreserving g μ μ')
    {x y : Ω' → ℝ} (hx : MemLp x 2 μ') (hy : MemLp y 2 μ') :
    (∫ σ, (x (g σ) - y (g σ))^2 ∂μ) = ∫ σ, (x σ - y σ)^2 ∂μ' := by
  have hm : AEStronglyMeasurable (fun σ => (x σ-y σ)^2) (μ.map g) := by
    rw [h.map_eq]
    exact (hx.sub hy).integrable_sq.aestronglyMeasurable
  have he := integral_map h.measurable.aemeasurable hm
  rw [h.map_eq] at he
  exact he.symm

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure Config} {Q : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : UnitFn} {a : ℕ → Spacing} {c : Spacing}
    {H : Point 2 → ℝ} {A Δ : ℝ} {X : Lp ℝ 2 Q.toMeasure}

theorem strong (r : Realization ρ ν.toMeasure Q π G
      (fun n => Planar.Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S (adjust c z) (a j)) (Q.map fun w => c.val • w))
    (hu : Stress.UnitCovariance (Q.map fun w => c.val • w) Δ)
    (hr : FirstZero.RegularLaw (Q.map fun w => c.val • w))
    (hd : Δ ∈ Set.Ioo (0:ℝ) (3/2)) (hA : 0 ≤ A) (h : Upper (3-Δ) A H)
    (hk : HasCompactSupport H) (hX : DensityReads hu (future.indicator H) X)
    (hm : MemLp (fun w => exp (X w)) 2 Q.toMeasure) :
    Tendsto (fun j => ∫ ξ, (exp (source (adjust c z) (a j) H (π j ξ)) - exp (X (G ξ)))^2 ∂ρ)
      atTop (𝓝 0) := by
  let w := adjust c z
  let g := fun n => h.cut n + slab Δ A n
  have hg (n) : Window (g n) := Sphere.Probe.sum_window (h.exhaust.window n) (slab_window hA _ _)
  obtain ⟨hf,hf',hf''⟩ := exp_limit hu hr h.exhaust.window (hX.limit hd h.exhaust)
  obtain ⟨_,_,hg'⟩ := exp_limit hu hr hg (bracket_limit hu hd hA h hX)
  have hv := ((hg'.sub hf'').add hf').const_mul 3
  rw [sub_self,add_zero,mul_zero] at hv
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => sq_nonneg _),fun ε hε => ?_⟩
  obtain ⟨m,he,hb⟩ := ((hv.eventually_lt_const hε).and (bracket h hk hA)).exists
  have hd' := (square_limit hν hS hl (hg m)).sub (square_limit hν hS hl (h.exhaust.window m))
  have ht := smooth r hν hS hl (h.exhaust.window m) (hf m)
  let D := ∫ ω, (exp (value c.val (h.cut m) ω) - exp (X ω))^2 ∂Q.toMeasure
  have hl' := ((hd'.add ht).add_const D).const_mul 3
  rw [add_zero] at hl'
  filter_upwards [hl'.eventually_lt_const he] with j hj
  let y := fun σ => exp (window S w (a j) (h.cut m) σ)
  have hx := input_mem w (a j) ν hk
  have hy : MemLp y 2 ν.toMeasure := window_mem hS ν _ _ (h.exhaust.window m)
  obtain ⟨h₁,h₂,h₃⟩ := hb w (a j)
  have hc := comparison hν (reads_window hS w (a j) (h.exhaust.window m).1)
    (source_sum w (a j) hk) (reads_window hS w (a j) (hg m).1) h₁ h₂ h₃
  refine (triangle (hx.comp_measurePreserving (r.mesh j)) (hy.comp_measurePreserving (r.mesh j))
    ((hf m).comp_measurePreserving r.field) (hm.comp_measurePreserving r.field)).trans_lt ?_
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ((transport (r.mesh j) hx hy).trans_le hc) le_rfl)
      (transport r.field (hf m) hm).le) (by norm_num : (0:ℝ) ≤ 3)) hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Laplace
