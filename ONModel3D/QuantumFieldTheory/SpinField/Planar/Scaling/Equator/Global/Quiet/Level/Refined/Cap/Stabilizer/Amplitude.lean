module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Vector
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Transfer the measured disk reading, including the vacuum response, from the chart to a physical orthogonal circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer

open Set Metric Filter MeasureTheory Real Critical Critical.Interaction
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Loop.Ratio (radius)
open Fast (vector)
open Scalar (Test)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {c Δ t T b₀ δ i o : ℝ} {p₁ : ℝ × ℝ} {p₀ : ℂ}
    {d : Scalar.Law Q c Δ} {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}

local notation "W" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => radius p₁

variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j d hΔ hT x p₁ t)

open UniqueCFT.Geometry.Wedge (Motion)

variable {U : Motion H} {Ω : H} {v s u : ℝ}

omit [TopologicalSpace.SeparableSpace H] in
theorem scaled (hs : 0 < s) (g : Pair (placed (planeNet G.net) s) u p₀ b₀ δ i o)
    (hL : s*10^5 ≤ v) {z : ℂ} (he : v^2+(s*b₀)^2 = ‖z-s • p₀‖^2) :
    Distant (s⁻¹ • z) p₀ (v/s) b₀ := by
  apply distant g ((le_div_iff₀' hs).mpr hL)
  have hh : s⁻¹ • z-p₀ = s⁻¹ • (z-s • p₀) := by rw [smul_sub,inv_smul_smul₀ hs.ne']
  rw [hh,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hs).le,mul_pow,← he]
  field_simp

local notation "F₀" => Window.innerForm W G.vacuum κ (Dyadic.step t) p₀ b₀ i o

include hν hS hp hQ hn r in
theorem large (hP : Pair W κ p₀ b₀ δ i o) (ha : Select.Aligned κ t (ball p₀ b₀))
    (z : ℂ) (hv : 0 < v) (hL : s₀*10^5 ≤ v)
    (he : v^2+(s₀*b₀)^2 = ‖z-s₀ • p₀‖^2) (a : Test Q c) :
    F₀ (vector j (a.circle d z hv)) = F₀ (vector j a) ∧
    Echo.amplitude j G.vacuum F₀ (a.circle d z hv) = Echo.amplitude j G.vacuum F₀ a := by
  have m := r.record.sample
  have hs := m.state.scale
  have hd := scaled hs hP hL he
  apply covariance hν hS hp hQ hn r z hv a
  intro U hU y hy hy'
  have hm : Action G s₀ κ (s₀⁻¹ • z) (v/s₀) U := by
    apply hd.action hs (ratio_mem m.patch) hU.1
    rw [smul_inv_smul₀ hs.ne',mul_div_cancel₀ _ hs.ne']
    exact hU.2
  exact far_reading hd hm hy hy' m.slit hP m.step ha (m.pairs p₀ b₀ hP.target)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer
end
