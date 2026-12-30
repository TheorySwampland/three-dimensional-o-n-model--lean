module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Slot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An exterior observation on one dilation-invariant law. For a fixed
support radius the product bound is uniform in the number of readings.
The constant may grow as the support radius increases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν}

structure Observer (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R₀ : ℝ) (Λ : Table →ₗ[ℝ] ℝ) : Prop where
  bound : ∀ B > (0:ℝ), ∃ K ≥ (1:ℝ), ∀ {n : ℕ} {v : Fin n → Point 2}
    {ρ M : Fin n → ℝ} {T : Fin n → Table}, Apart R₀ v ρ T →
    (∀ i, ‖v i‖ + ρ i ≤ B) → (∀ i, Priced hν F p Q (T i) (ρ i) (M i)) →
    |Λ (∏ i, place (v i) (T i))| ≤ K^(n+1) * ∏ i, M i

/-- Stress templates and an exterior observation at the same physical law. -/
structure View (hν : IsFreeBoundaryState betaChi ν) (F : LatticeFamily) (p : RealTest)
    (s : System Q Δ)
    (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)) (W : Fin 3 → Fin 3 → Table) (κ M δ : ℝ)
    (R₀ : ℝ) (Λ : Table →ₗ[ℝ] ℝ) : Prop where
  raw : IsRawField F
  probe : p ≠ 0
  fixed : ∀ t, Equator.Orbit.timeAct p t Q = Q
  cluster : Q ∈ clusterLaws ν F p
  scales : Scales Q Δ
  dimension : 0 ≤ Δ
  size : 0 < R₀
  stress : Stress s T
  templates : Templates hν F p s T W κ M δ
  observer : Observer hν F p Q R₀ Λ

variable {n : ℕ}

theorem Observer.positions (c : Observer hν F p Q R₀ Λ) (x : Config 2 n) (ρ : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ {M : Fin n → ℝ} {T : Fin n → Table}, Apart R₀ x (fun _ => ρ) T →
      (∀ i, Priced hν F p Q (T i) ρ (M i)) →
      |Λ (∏ i, place (x i) (T i))| ≤ K^(n+1) * ∏ i, M i := by
  obtain ⟨K,hK,h⟩ := c.bound (‖x‖ + |ρ| + 1) (by positivity)
  refine ⟨K,hK,fun {M T} ha => h ha fun i => ?_⟩
  exact (add_le_add (norm_le_pi_norm x i) (le_abs_self _)).trans (le_add_of_nonneg_right one_pos.le)

theorem Observer.moving (c : Observer hν F p Q R₀ Λ) (x : Config 2 n) (ρ : ℝ)
    {L : Set (Point 2)} (hL : IsCompact L) :
    ∃ K ≥ (1:ℝ), ∀ y ∈ L, ∀ {M : Fin (n+1) → ℝ} {T : Fin (n+1) → Table},
      Apart R₀ ((Fin.cons y x : Config 2 (n+1))) (fun _ => ρ) T →
      (∀ i, Priced hν F p Q (T i) ρ (M i)) →
      |Λ (∏ i, place ((Fin.cons y x : Config 2 (n+1)) i) (T i))| ≤ K^(n+2) * ∏ i, M i := by
  obtain ⟨B,hB⟩ := hL.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨K,hK,h⟩ := c.bound (‖x‖ + |B| + |ρ| + 1) (by positivity)
  refine ⟨K,hK,fun y hy {M T} ha => h ha fun i => ?_⟩
  have hb : ‖y‖ ≤ B := hB y hy
  cases i using Fin.cases with
  | zero =>
    simp only [Fin.cons_zero]
    linarith only [hb,norm_nonneg x,le_abs_self B,le_abs_self ρ]
  | succ i =>
    simp only [Fin.cons_succ]
    linarith only [norm_le_pi_norm x i,abs_nonneg B,le_abs_self ρ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
