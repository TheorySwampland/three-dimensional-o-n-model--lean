module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Tower.Edge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Construct a single chain for the full and the weighted estimates,
using the same microscopic map and the same sparse children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Reference Reference.Boundary Reference.Locality
open Filter Finset Real
open scoped Topology Classical

namespace Tower

variable {m : ℕ} {X : Fin (m+1) → Type*} [∀ i, Fintype (X i)]
    {V : Fin (m+1) → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {E W Z I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I]
    {ρ K : ℝ}

structure Ladder (V : Fin (m+1) → Type*) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] (X : Fin (m+1) → Type*) [∀ i, Fintype (X i)]
    (E W Z I : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype I] (K : ℝ) where
  site : ∀ i, Site (V i) W (X i) Z K
  q : W →L[ℝ] E
  b : E →L[ℝ] W
  j : E →L[ℝ] W
  A : ∀ i : Fin m, V i.castSucc →L[ℝ] V i.succ
  one : 1 ≤ K
  read : ‖q‖ ≤ K
  write : ‖b‖ ≤ K
  micro : ‖j‖ ≤ K
  project : ∀ y, q (b y) = y
  error : ‖1 - q.comp j‖ ≤ 1/2
  edge : ∀ i : Fin m, Edge (site i.castSucc) (site i.succ) q b (A i) I

namespace Ladder

variable (a : Ladder V X E W Z I K)

structure Decay (a : Ladder V X E W Z I K) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  small : ρ ≤ 1
  margin : 4 * gain (4*K^2) ^ 2 * ρ ≤ 1/2
  high : ∀ (i : Fin m) x, (a.site i.castSucc).Q a.q x = 0 →
    ‖a.A i x‖ ≤ 4*K^2 * ρ^3 * ‖x‖
  spatial : ∀ z (i : Fin m) x, (a.site i.castSucc).Q a.q x = 0 →
    ‖(a.site i.succ).P z (a.A i x)‖ ≤ 4*K^2 * ρ^3 * ‖(a.site i.castSucc).P z x‖

variable [CompleteSpace E] [Nonempty I]

def system : System V X E Z (4*K^2) where
  Q i := (a.site i).Q a.q
  S i := (a.site i).S a.b
  A := a.A
  J := (a.site 0).S a.j
  r z i := (a.site i).r z
  P z i := (a.site i).P z
  project i := (a.site i).project a.q a.b a.project
  first := (inlet ((a.site 0).inlet_bound a.q a.j a.error)).some
  back i := ((a.edge i).back a.one).some

theorem control (h : a.Decay ρ) : a.system.Control ρ := by
  have ho := a.one
  have hk := zero_le_one.trans ho
  have he : K^2 ≤ 4*K^2 := by nlinarith [sq_nonneg K]
  refine ⟨by nlinarith, h.positive, h.small, h.margin,
    fun i => ((a.site i).norm_Q a.q hk a.read).trans he,
    fun i => ((a.site i).norm_S a.b hk a.write).trans he, ?_, h.high,
    fun z i => (a.site i).evaluate a.q z,
    fun z i => (a.site i).represent a.b z,
    fun z => (a.site 0).represent a.j z, h.spatial⟩
  change ‖(a.site 0).S a.j‖ * 2 ≤ 4*K^2
  nlinarith [(a.site 0).norm_S a.j hk a.micro,sq_nonneg K]

end Ladder

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
