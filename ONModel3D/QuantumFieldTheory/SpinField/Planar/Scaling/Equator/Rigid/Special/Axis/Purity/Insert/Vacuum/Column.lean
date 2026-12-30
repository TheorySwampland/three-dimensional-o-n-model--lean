module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Stage
import Mathlib.Tactic.Linarith

/-! Pass the dilation formula through the stress limit. The change
of the template scale leaves precisely the cubic factor. -/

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
open Critical.Interaction (Scales)
open Equator.Quiet.Level (Keeps)
open Equator.Quiet.Level.Disk (scale_keeps scaleField scaleTest scaleField_apply)
open UniqueCFT.Geometry.Wedge (Motion)
open Selection.Network.Eliminate.Origin.Cap.Traction (stretch_scaled scale_fine)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "Ω" => origin hν (nested_le U hW) g.tends
local notation "H" => Hilbert hν (nested_le U hW) g.tends

variable (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (X : Column g)

include hn

set_option maxHeartbeats 900000 in
theorem transport_column {J : space g.Q →ₗᵢ[ℂ] H} (hj : Radial.Element.SmoothVacuum g hW J)
    {s : ℝ} (hs : 0 < s) {V : Motion H} (hV : ∀ x, V (J x) = J ((scale_keeps X.scales hs).act x))
    (k : Fin 3) (a : ℝ) (ha : 0 < a) :
    X.value hW k a a Ω ∈ Set.range J ∧
    V (X.value hW k a a Ω) = s^3 • X.value hW k (s*a) (s*a) Ω := by
  let L := a / 32
  have hL : 0 < L := div_pos ha (by norm_num)
  have h₀ : 16 * L < a := by unfold L; linarith only [ha]
  have h : ∀ᶠ e : ℝ in 𝓝[>] 0, X.approx hW k a a e Ω ∈ Set.range J ∧
      V (X.approx hW k a a e Ω) = s^3 • X.approx hW k (s*a) (s*a) (s*e) Ω := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
    have h₁ : 2 * e < L := by linarith only [he.2]
    have h₂ : 2 * (s * e) < s * L := by rw [mul_left_comm]; exact mul_lt_mul_of_pos_left h₁ hs
    have h₃ := X.clean k (mul_pos hs he.1) h₂
    have h₄ := scaled_clearance hs h₀
    have h₅ : stretch X.Δ s (X.entry k e) = s^3 • X.entry k (s*e) := by
      unfold Column.entry
      rw [stretch_scaled hs he.1, Real.rpow_ofNat]
    obtain ⟨hJ, hV'⟩ := transport_table g hW hn X.scales hs hj hV (X.clean k he.1 h₁) hL h₀
    rw [h₅, g.op_smul hW g.follows_cell (mul_pos hs hL).le h₃ h₄ h₄,
      _root_.smul_apply, Complex.coe_smul] at hV'
    exact ⟨hJ, hV'⟩
  have ht := (X.converges hW k ha ha).eval_const Ω
  have ht' := ((X.converges hW k (mul_pos hs ha) (mul_pos hs ha)).eval_const Ω).comp (scale_fine hs)
  exact ⟨J.isometry.isClosedEmbedding.isClosed_range.mem_of_tendsto ht (h.mono fun _ he => he.1),
    tendsto_nhds_unique_of_eventuallyEq ((V.continuous.tendsto _).comp ht)
      (ht'.const_smul (s^3)) (h.mono fun _ he => he.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
