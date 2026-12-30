module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Norm
import Mathlib.Tactic.Linarith

/-! The limiting mixed pairing saturates the upper bound on the
vacuum norm. Thus smooth projected words converge in norm to the
vacuum vector of the monic table, up to the component normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Planar.Recovery.Plane (futureSpace project space)
open Radial.Element (Admissible)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex


private theorem saturation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {x : ℕ → E} {v : E} {A p : ℝ} {c : ℕ → ℝ}
    (hv : ‖v‖ ^ 2 ≤ p) (hx : Tendsto (fun j => ‖x j‖ ^ 2) atTop (𝓝 (A ^ 2 * p)))
    (hc : Tendsto c atTop (𝓝 (A * p))) (he : ∀ᶠ j in atTop, ⟪x j, v⟫_ℂ = (c j : ℂ)) :
    Tendsto x atTop (𝓝 ((A : ℂ) • v)) := by
  let d := A ^ 2 * p - 2 * (A * (A * p)) + A ^ 2 * ‖v‖ ^ 2
  have ht : Tendsto (fun j => ‖x j - (A : ℂ) • v‖ ^ 2) atTop (𝓝 d) := by
    refine ((hx.sub ((hc.const_mul A).const_mul 2)).add_const (A ^ 2 * ‖v‖ ^ 2)).congr' ?_
    filter_upwards [he] with j hj
    rw [norm_sub_sq (𝕜 := ℂ), inner_smul_right, hj, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← Complex.ofReal_mul]
    rfl
  have hd : d = 0 := by
    refine le_antisymm ?_ (ge_of_tendsto' ht fun _ => sq_nonneg _)
    dsimp only [d]
    linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg A)]
  rw [hd] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

variable {m : ℕ} {z : Fin m → Location} {a ρ : ℝ}
variable {F : ℕ → Fin m → RealTest} {r : ℕ → ℝ}

private theorem admissible (hz : Function.Injective z) (hp : ∀ i, 0 < z i 0)
    (hr : Tendsto r atTop (𝓝 0)) (hb : ∀ j i, IsUnitBumpAt (F j i) (z i) (r j)) :
    ∀ᶠ j in atTop, Admissible (F j) := by
  have ht : ∀ᶠ j in atTop, ∀ i, r j < z i 0 :=
    eventually_all.mpr fun i => hr.eventually_lt_const (hp i)
  filter_upwards [FirstZero.Ball.eventually_separate hz hr hb, ht] with j hj h
  refine ⟨fun i => (hb j i).hasCompactSupport, ?_, hj⟩
  intro i x hx
  have h₀ : x ∈ closedBall (z i) (r j) :=
    closure_minimal (hb j i).support isClosed_closedBall hx
  have h₁ := (dist_le_pi_dist x (z i) 0).trans_lt ((mem_closedBall.mp h₀).trans_lt (h i))
  rw [Real.dist_eq, abs_lt] at h₁
  linarith only [h₁.1]

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends

variable (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))

include hn

theorem strong {J : space g.Q →ₗᵢ[ℂ] H} (hj : Radial.Element.SmoothVacuum g hW J)
    (l : Fin m → Fin 2) (hz : Function.Injective z)
    (hv : ∀ i, z i ∈ ball 0 ρ) (hρ : 0 < ρ) (ha : 16 * ρ < a)
    (hr : Tendsto r atTop (𝓝 0)) (hb : ∀ j i, IsUnitBumpAt (F j i) (raised a z i) (r j)) :
    Tendsto (fun j => J (project g.Q (packet g l (F j)))) atTop
      (𝓝 ((factor g.Q m : ℂ) • g.op hW g.cell (monic l z) a a Ω)) := by
  have ha' : ρ < a := by linarith only [hρ, ha]
  have hm := admissible (raised_injective hz a) (raised_positive hv ha') hr hb
  have hZ := clean_monic l hz hv
  refine saturation (norm_square g hW hZ hρ ha) ?_ (entry_limit g l hz hv ha' hr hb) ?_
  · refine (doubled_limit g l hz hv ha' hr hb).congr' ?_
    filter_upwards [hm] with j hj'
    rw [J.norm_map, project_square g _ _ hn hj']
  · filter_upwards [hm] with j hj'
    exact hj l (F j) hj'.compact hj'.future hj'.separate (packet_ae g l _) hρ hZ ha ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
