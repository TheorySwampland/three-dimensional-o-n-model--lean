module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Aligned.Prediction.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Entry.Plane

/-! Finite intersections of measured events are represented by the
products of their reducing cylinder readings, on the same coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

variable {Ξ E : Type*} [MeasurableSpace Ξ] [MeasurableSpace E]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index}

abbrev mark (s : Set E) := s.indicator (fun _ => (1:ℝ))

omit [MeasurableSpace E] in
theorem mark_unit (s : Set E) (x : E) : 0 ≤ mark s x ∧ mark s x ≤ 1 := by
  by_cases h : x ∈ s <;> simp [mark,h]

def Event (ρ : Measure Ξ) (π : ℕ → Ξ → Config) (g : Ξ → E)
    (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer) (A M : VonNeumannAlgebra H) (s : Set E) : Prop :=
  MeasurableSet s ∧ ∃ a : ℕ → Reading, (∀ n σ, 0 ≤ (a n).value σ) ∧
    Square ρ (fun n x => (a n).value (π n x)) (mark s ∘ g) ∧
    Reduces S M (op V a) ∧ pullback S (op V a) ∈ A.commutant

variable {ρ : Measure Ξ} [IsFiniteMeasure ρ] {π : ℕ → Ξ → Config} {g : Ξ → E}
    {S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer} {A M : VonNeumannAlgebra H} {s t : Set E}

theorem Event.full : Event ρ π g S A M univ := by
  have h₁ : pullback S (1 : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) = 1 := by
    apply ContinuousLinearMap.ext
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [pullback_inner]
    exact S.inner_map_map _ _
  refine ⟨MeasurableSet.univ,fun _ => constant,fun _ _ => zero_le_one,?_,?_,?_⟩
  · have h : mark (univ : Set E) ∘ g = fun _ => (1:ℝ) := by simp [mark,Function.comp_def]
    rw [h]
    refine ⟨memLp_const _,fun _ => memLp_const (1:ℝ),?_⟩
    change Tendsto (fun _ : ℕ => ∫ _ : Ξ, ((1:ℝ)-1)^2 ∂ρ) atTop (𝓝 0)
    simp
  · rw [op_one]
    exact ⟨by rw [h₁]; exact M.one_mem,fun _ => by rw [h₁]; rfl,
      fun _ => by rw [h₁,star_one,star_one]; rfl⟩
  · rw [op_one,h₁]
    exact A.commutant.one_mem

theorem measurable_value (a : Reading) : Measurable a.value :=
  (measurable_of_countable a.f).comp (Entry.measurable_observe a.s)

set_option maxHeartbeats 800000 in
theorem Event.inter (hs : Event ρ π g S A M s) (ht : Event ρ π g S A M t)
    (hπ : ∀ n, Measurable (π n)) (hg : Measurable g) : Event ρ π g S A M (s ∩ t) := by
  obtain ⟨h₁,a,ha,hsa,hra,hca⟩ := hs
  obtain ⟨h₂,b,hb,hsb,hrb,hcb⟩ := ht
  refine ⟨h₁.inter h₂,fun n => multiply (a n) (b n),
    fun n σ => mul_nonneg (ha n σ) (hb n σ),?_,?_,?_⟩
  · have he : mark (s ∩ t) ∘ g = fun x => (mark s ∘ g) x * (mark t ∘ g) x := by
      funext x
      by_cases hx : g x ∈ s <;> by_cases hy : g x ∈ t <;> simp [mark,hx,hy]
    rw [he]
    exact square_unit_mul hsa hsb ((measurable_const.indicator h₁).comp hg)
      (fun n => (measurable_value _).comp (hπ n)) ((measurable_const.indicator h₂).comp hg)
      (fun n => (measurable_value _).comp (hπ n))
      (fun _ => mark_unit _ _)
      (fun n x => ⟨ha n (π n x),(le_abs_self _).trans ((a n).le_one _)⟩)
      (fun _ => mark_unit _ _)
      (fun n x => ⟨hb n (π n x),(le_abs_self _).trans ((b n).le_one _)⟩)
  · rw [op_multiply]
    exact hra.mul hrb
  · rw [op_multiply,hra.left]
    exact A.commutant.mul_mem hca hcb

theorem Event.finite {I : Type*} [Finite I] {s : I → Set E}
    (h : ∀ i, Event ρ π g S A M (s i)) (hπ : ∀ n, Measurable (π n)) (hg : Measurable g) :
    Event ρ π g S A M (⋂ i, s i) := by
  have he (u : Set I) (hu : u.Finite) : Event ρ π g S A M (⋂ i ∈ u, s i) := by
    induction u, hu using Set.Finite.induction_on with
    | empty => simpa using (Event.full (ρ := ρ) (π := π) (g := g) (S := S) (A := A) (M := M))
    | @insert i u _ _ ih =>
      rw [Set.biInter_insert]
      exact (h i).inter ih hπ hg
  simpa using he Set.univ Set.finite_univ

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
