module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Travel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Preparation

/-! Distant coefficients tested on discrete preparations determine coefficients
on the physical Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter MeasureTheory
open Recovery.Plane.Cone
open Light.Plane (Hilbert Discrete family nested_le toWhole time toWhole_heat wholePower step
  step_norm count discrete_total time_dense)
open Light.Ultra (act sections vector operator_vector)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

private theorem total_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : E →L[ℂ] E) (hA : DenseRange A) {S : Set E}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤) :
    (Submodule.span ℂ (A '' S)).topologicalClosure = ⊤ := by
  have hd : Dense (Submodule.span ℂ S : Set E) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, hS, Submodule.top_coe]
  have hi := hA.dense_image A.continuous hd
  have he : A '' (Submodule.span ℂ S : Set E) = (Submodule.span ℂ (A '' S) : Set E) := by
    exact congrArg (fun K : Submodule ℂ E => (K : Set E)) (Submodule.map_span A.toLinearMap S)
  rw [he] at hi
  apply SetLike.coe_injective
  rw [Submodule.topologicalClosure_coe, hi.closure_eq, Submodule.top_coe]

private theorem total_annihilates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (f : E →L[ℂ] ℂ) (hf : ∀ x ∈ S, f x = 0) (x : E) : f x = 0 := by
  have hs : Submodule.span ℂ S ≤ LinearMap.ker f.toLinearMap :=
    Submodule.span_le.mpr fun y hy => LinearMap.mem_ker.mpr (hf y hy)
  have ht := (Submodule.span ℂ S).topologicalClosure_minimal hs f.isClosed_ker
  rw [hS] at ht
  exact LinearMap.mem_ker.mp (ht (show x ∈ (⊤ : Submodule ℂ E) from Submodule.mem_top))

private theorem coefficients_of_total {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (J : E →L[ℂ] F) (B : F →L[ℂ] F) {S : Set E}
    (hS : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (h : ∀ x ∈ S, ∀ y ∈ S, inner ℂ (J x) (B (J y)) = 0) (x y : E) :
    inner ℂ (J x) (B (J y)) = 0 := by
  have hleft (v : E) (hv : v ∈ S) : inner ℂ (J x) (B (J v)) = 0 := by
    let f := (innerSL ℂ (B (J v))).comp J
    have hf (u : E) (hu : u ∈ S) : f u = 0 := by
      change inner ℂ (B (J v)) (J u) = 0
      rw [← inner_conj_symm, h u hu v hv, map_zero]
    have hx : inner ℂ (B (J v)) (J x) = 0 := total_annihilates hS f hf x
    rw [← inner_conj_symm, hx, map_zero]
  exact total_annihilates hS ((innerSL ℂ (J x)).comp (B.comp J)) hleft y

variable {ν : ProbabilityMeasure Config} {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {t : ℕ → ℝ} (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht

theorem unshift_discrete (i : Fin 2) (b : Bool) (B : Ray.Ambient ν U →L[ℂ] Ray.Ambient ν U)
    (h : ∀ ξ η : sections (family ν), Discrete hν t ξ → Discrete hν t η →
      ∃ C : ℝ, ∀ p q : ℕ → ℕ, Ray.Beyond U t C p → Ray.Beyond U t C q →
        inner ℂ (vector U (Position.travel hν i b p ξ))
          (B (vector U (Position.travel hν i b q η))) = 0) (x y : H) :
    inner ℂ (J x) (B (J y)) = 0 := by
  let S : Set H := {z | ∃ ξ, Discrete hν t ξ ∧ vector U ξ = J z}
  let A := time hν (nested_le U hW) ht (((1 : ℝ) : ℂ) * Complex.I)
  let D := wholePower (step hν) (step_norm hν) (count t 1)
  have hd (z : H) (χ : sections (family ν)) (he : vector U χ = J z) :
      vector U (act D χ) = J (A z) := by
    dsimp only [A, D]
    rw [toWhole_heat hν hW ht (s := 1) one_pos, ← he, operator_vector]
  have htests : ∀ u ∈ A '' S, ∀ v ∈ A '' S, inner ℂ (J u) (B (J v)) = 0 := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    obtain ⟨ξ, hξ, heξ⟩ := hu
    obtain ⟨η, hη, heη⟩ := hv
    apply Ray.heated hν i b ht hW (r := 1) one_pos u v
    obtain ⟨C, hC⟩ := h (act D ξ) (act D η) (hξ.delay (s := 1) one_pos) (hη.delay (s := 1) one_pos)
    refine ⟨C, fun p q hp hq => ?_⟩
    change inner ℂ (Ray.move hν U i b p (J (A u))) (B (Ray.move hν U i b q (J (A v)))) = 0
    rw [← hd u ξ heξ, ← hd v η heη, Position.move_vector, Position.move_vector]
    exact hC p q hp hq
  have hspan : (Submodule.span ℂ (A '' S)).topologicalClosure = ⊤ :=
    total_image A (time_dense hν (nested_le U hW) ht (s := 1) one_pos) (discrete_total hν hW ht)
  exact coefficients_of_total (J).toContinuousLinearMap B hspan htests x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
