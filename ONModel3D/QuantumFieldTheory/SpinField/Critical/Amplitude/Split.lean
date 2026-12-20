module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Aligned
import Mathlib.MeasureTheory.Integral.Prod

/-! Use the product prior to compare integrals in an inner region
for each value of the remaining coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

variable {D Λ : Finset Site} {A : Type}

def read (h : D ⊆ Λ) (u : ↥Λ → A) (x : ↥D) : A := u ⟨x.val,h x.property⟩

def put (_h : D ⊆ Λ) (u : ↥Λ → A) (v : ↥D → A) (x : ↥Λ) : A :=
  if hx : x.val ∈ D then v ⟨x.val,hx⟩ else u x

theorem read_put (h : D ⊆ Λ) (u : ↥Λ → A) (v : ↥D → A) : read h (put h u v) = v := by
  funext x
  simp [read,put]

theorem put_read (h : D ⊆ Λ) (u : ↥Λ → A) : put h u (read h u) = u := by
  funext x
  simp [put,read]

theorem continuous_read [TopologicalSpace A] (h : D ⊆ Λ) : Continuous (read (A := A) h) :=
  continuous_pi fun _ => continuous_apply _

theorem continuous_put [TopologicalSpace A] (h : D ⊆ Λ) (u : ↥Λ → A) :
    Continuous (put h u) := by
  apply continuous_pi
  intro x
  by_cases hx : x.val ∈ D
  · simp only [put,dite_eq_left hx]
    exact continuous_apply _
  · simp only [put,dite_eq_right hx]
    exact continuous_const

theorem put_otherBlock (h : D ⊆ Λ) (u : ↥Λ → I) (v : ↥D → I) :
    otherBlock (put h u v) = put h (otherBlock u) (otherBlock v) := by
  funext x
  by_cases hx : x.val ∈ D <;> simp [put,otherBlock,hx]

theorem profile_put (h : D ⊆ Λ) (ρ c : Site → ℝ) (u : ↥Λ → I) (v : ↥D → I) :
    profile ρ c (put h u v) = profile ρ (profile ρ c u) v := by
  funext x
  by_cases hx : x ∈ D
  · simp only [profile_in _ _ _ (h hx),profile_in _ _ _ hx,radius,put,dite_eq_left hx]
  · rw [profile_out _ _ _ hx]
    by_cases hy : x ∈ Λ
    · simp only [profile_in _ _ _ hy,radius,put,dite_eq_right hx]
    · simp only [profile_out _ _ _ hy]

theorem density_put (h : D ⊆ Λ) (β : ℝ) (ρ c d : Site → ℝ) (u : ↥Λ → I) (v : ↥D → I) :
    density β Λ ρ c d (put h u v) =
      density β Λ ρ (profile ρ c u) (profile ρ d (otherBlock u)) v := by
  simp only [density,profile_put,put_otherBlock]

theorem integral_compare (h : D ⊆ Λ) {F G : (↥Λ → I) → ℝ}
    (hf : Continuous F) (hg : Continuous G)
    (hc : ∀ u, (∫ v, F (put h u v) ∂prior D) ≤ ∫ v, G (put h u v) ∂prior D) :
    (∫ u, F u ∂prior Λ) ≤ ∫ u, G u ∂prior Λ := by
  obtain ⟨T,hd,he⟩ : ∃ T : Finset Site, Disjoint T D ∧ T ∪ D = Λ :=
    ⟨Λ \ D,Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2 hy,
      Finset.sdiff_union_of_subset h⟩
  subst Λ
  let e := MeasurableEquiv.piFinsetUnion (fun _ => I) hd
  have hp : MeasurePreserving e ((prior T).prod (prior D)) (prior (T ∪ D)) :=
    measurePreserving_piFinsetUnion hd (fun _ => amplitudePrior)
  have hi := hp.integrable_comp_of_integrable
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hj := hp.integrable_comp_of_integrable
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
  simp only [Function.comp_def] at hi hj
  rw [← hp.integral_comp e.measurableEmbedding F,← hp.integral_comp e.measurableEmbedding G,
    integral_prod _ hi,integral_prod _ hj]
  refine integral_mono hi.integral_prod_left hj.integral_prod_left fun ξ => ?_
  have he (v : ↥D → I) : put h (e (ξ,0)) v = e (ξ,v) := by
    funext x
    by_cases hx : x.val ∈ D
    · rw [put,dite_eq_left hx]
      exact (Equiv.piFinsetUnion_right (fun _ => I) hd (f := ξ) (g := v) hx x.property).symm
    · have ht := (Finset.mem_union.mp x.property).resolve_right hx
      rw [put,dite_eq_right hx]
      exact (Equiv.piFinsetUnion_left (fun _ => I) hd (f := ξ) (g := 0) ht x.property).trans
        (Equiv.piFinsetUnion_left (fun _ => I) hd (f := ξ) (g := v) ht x.property).symm
  simpa only [he] using hc (e (ξ,0))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
