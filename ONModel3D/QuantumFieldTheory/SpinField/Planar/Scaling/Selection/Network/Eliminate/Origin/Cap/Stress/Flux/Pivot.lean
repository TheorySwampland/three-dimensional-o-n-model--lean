module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Flux.Derivative

/-! Isolating any specified mark leaves the joint limits unchanged. -/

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

variable {i : Fin (n+1)} {z : Config 2 (n+1)} {χ : Point 2 → ℝ}

/-- Bring the selected entry to the front, preserving the order of the others. -/
def pivot {α : Type*} (i : Fin (n+1)) (u : Fin (n+1) → α) : Fin (n+1) → α :=
  Fin.cons (u i) (u ∘ i.succAbove)

theorem pivot_free (i : Fin (n+1)) (h : Free₀ R₀ z) : Free₀ R₀ (pivot i z) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,h.1.comp Fin.succAbove_right_injective⟩,?_⟩
  · rintro ⟨k,hk⟩
    exact i.succAbove_ne k (h.1 hk)
  intro k
  cases k using Fin.cases with
  | zero => exact h.2 i
  | succ k => exact h.2 (i.succAbove k)

theorem pivot_slope (h : Screen R₀ (z i) (z ∘ i.succAbove) χ) (hz : Free₀ R₀ z)
    {y : Point 2} (hy : y ∈ tsupport (fderiv ℝ χ)) : Free₀ R₀ (Fin.cons y z) := by
  have ht := h.slope hy
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,hz.1⟩,?_⟩
  · rintro ⟨k,hk⟩
    apply (Fin.cons_injective_iff.mp ht.1).1
    by_cases he : k = i
    · subst k
      exact ⟨0,hk⟩
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq he
    exact ⟨l.succ,hk⟩
  intro k
  cases k using Fin.cases with
  | zero => exact ht.2 0
  | succ k => exact hz.2 k

theorem pivot_array (i : Fin (n+1)) (η : Fin (n+1) → Mark) (z : Config 2 (n+1)) (e : ℝ) :
    array Δ W (fun _ => e) η z = array Δ W (fun _ => e) (pivot i η) (pivot i z) := by
  unfold array
  rw [Fin.prod_univ_succAbove _ i,Fin.prod_univ_succ]
  rfl

theorem pivot_mean (S : Scene hν s T W κ M δ m X U K Λ) (i : Fin (n+1)) (η : Fin (n+1) → Mark)
    (h : Free₀ R₀ z) : mean Λ Δ W η z = lone Λ Δ W (η ∘ i.succAbove) (z ∘ i.succAbove) (η i) (z i) := by
  refine tendsto_nhds_unique ((S.limit η h).comp fine_diagonal)
    (((S.limit (pivot i η) (pivot_free i h)).comp fine_diagonal).congr fun e => ?_)
  exact congrArg Λ (pivot_array i η z e).symm

theorem pivot_density (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin (n+1) → Mark)
    (h : Screen R₀ (z i) (z ∘ i.succAbove) χ) (hz : Free₀ R₀ z) (V : Point 2 → Point 2) :
    density (tensorAt Λ Δ W η z) V χ = density (tensorAt Λ Δ W (pivot i η) (pivot i z)) V χ := by
  ext y
  by_cases hy : y ∈ tsupport (fderiv ℝ χ)
  · have he : tensorAt Λ Δ W η z y = tensorAt Λ Δ W (pivot i η) (pivot i z) y := by
      ext a b
      refine tendsto_nhds_unique (S.entry_limit η (pivot_slope h hz hy) a b)
        ((S.entry_limit (pivot i η) (h.slope hy) a b).congr fun e => ?_)
      rw [pivot_array i η z e]
      rfl
    simp only [density,he]
  simp [density,image_eq_zero_of_notMem_tsupport hy]

theorem pivot_charge (S : Scene hν s T W κ M δ m X U K Λ) (η : Fin (n+1) → Mark)
    (h : Screen R₀ (z i) (z ∘ i.succAbove) χ) (hz : Free₀ R₀ z) (V : Point 2 → Point 2) :
    charge (tensorAt Λ Δ W η z) V χ = charge (tensorAt Λ Δ W (pivot i η) (pivot i z)) V χ :=
  congrArg (fun f : Point 2 → ℝ => ∫ y : Point 2, f y) (pivot_density S η h hz V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Flux
end
