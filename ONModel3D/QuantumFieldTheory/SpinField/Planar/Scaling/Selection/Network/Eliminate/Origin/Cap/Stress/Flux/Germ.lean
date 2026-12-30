module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Fixed

/-! A magnetic mark follows a local conformal field and a stress mark
follows a translation. Each local charge splits into its directional
derivative and a scalar weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (Tensor magneticExtension)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux (jac)
open Planar.Stress.WardFlux.Single (Killing)
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {x : Point 2} {z : Config 2 n} {V : Point 2 → Point 2} {μ : Mark} {r : ℝ}

/-- Permitted local fields, with their logarithmic rates. -/
inductive Acts (Δ : ℝ) (x : Point 2) : Mark → (Point 2 → Point 2) → ℝ → Prop
  | magnetic (l : Fin 2) (V : Point 2 → Point 2) (smooth : ContDiff ℝ ∞ V) (killing : Killing V) :
      Acts Δ x (.inl l) V (primaryRate Δ V x)
  | entry (a : Fin 3 × Fin 3) (v : Point 2) : Acts Δ x (.inr a) (fun _ => v) 0

theorem Acts.smooth (h : Acts Δ x μ V r) : ContDiff ℝ ∞ V := by
  cases h with
  | magnetic _ _ hs _ => exact hs
  | entry => exact contDiff_const

theorem Acts.killing (h : Acts Δ x μ V r) : Killing V := by
  cases h with
  | magnetic _ _ _ hk => exact hk
  | entry => exact Killing.constant _

theorem Acts.leading (ha : Acts Δ x μ V r) {χ : Point 2 → ℝ} (h : Screen R₀ x z χ)
    (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark) :
    charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) V χ =
      (∑ j, V x j * charge (tensorAt Λ Δ W (Fin.cons μ η) (Fin.cons x z)) (fun _ => axis j) χ) +
        r * lone Λ Δ W η z μ x := by
  cases ha with
  | magnetic l _ hs hk => exact h.field S η l hs hk
  | entry a v =>
    rw [zero_mul,add_zero]
    exact h.constant S η (.inr a) v

/-- A compact cutoff which surrounds just one mark and misses the input. -/
structure Surrounds (R₀ : ℝ) (z : Config 2 n) (i : Fin n) (χ : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  outside : ∀ y ∈ tsupport χ, y ∈ beyond R₀
  apart : ∀ k, k ≠ i → z k ∉ tsupport χ
  center : χ =ᶠ[𝓝 (z i)] fun _ => 1
  slope : ∀ y ∈ tsupport (fderiv ℝ χ), Free₀ R₀ (Fin.cons y z)

theorem select_charge (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin n → Mark) (hz : Free₀ R₀ z)
    (i : Fin n) (ha : Acts Δ (z i) (η i) V r) :
    ∃ χ, Surrounds R₀ z i χ ∧ charge (tensorAt Λ Δ W η z) V χ =
      (∑ j, V (z i) j * component (mean Λ Δ W η) (i,j) z) + r * mean Λ Δ W η z := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    obtain ⟨χ,h⟩ := exists_screen (pivot_free i hz)
    refine ⟨χ,⟨h.smooth,h.compact,fun y hy => (h.safe y hy).2 0,?_,h.one,fun _ hy =>
      pivot_slope h hz hy⟩,?_⟩
    · intro k hk hy
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      exact (Fin.cons_injective_iff.mp (h.safe _ hy).1).1 ⟨l,rfl⟩
    rw [pivot_charge S η h hz V,pivot_mean S i η hz]
    refine (ha.leading h S (η ∘ i.succAbove)).trans (congrArg (· + _) ?_)
    refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
    exact ((pivot_derivative S η hz j h).deriv.trans (pivot_charge S η h hz _)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
