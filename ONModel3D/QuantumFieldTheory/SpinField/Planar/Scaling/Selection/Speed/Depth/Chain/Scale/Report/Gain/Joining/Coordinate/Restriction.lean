module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Exterior

/-! Test vectors may vary on the good set. Extend them by zero
off that set to use strong convergence on the original filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Equator.Rigid (normalizedKernel normalizedLaw)
open Network.Eliminate (low)
open Network.Flow.Cut (Combination)
open Spherical (labels Strong Weak CompactBound Fourth Arbitrary Motion)
open Spherical.Forecast (layer)

variable {I T : Type} {l : Filter I} {P : I → FieldLaw 2}
    {k : I → Kernel 2} {δ : I → ℝ} {S : Set I} {D : ℝ}

variable {v : ∀ i, Hall (k i) (δ i)} {v₀ : Hall K Δ}

theorem strong_subtype (hS : S ∈ l) (h : Strong l v v₀) :
    Strong (k := k ∘ (Subtype.val : S → I)) (δ := δ ∘ (Subtype.val : S → I))
      (comap (Subtype.val : S → I) l) (fun i => v i.val) v₀ := by
  let b : S → I := Subtype.val
  have hr : Set.range b ∈ l := mem_of_superset hS fun i hi => ⟨⟨i,hi⟩,rfl⟩
  have hb : Tendsto b (comap b l) l := tendsto_comap
  obtain ⟨C,hC⟩ := h.weak.1
  refine ⟨⟨⟨C,hb.eventually hC⟩,fun a => (h.weak.2 a).comp hb⟩,?_⟩
  intro w w₀ hw
  let F (i : I) : Hall (k i) (δ i) := if hi : i ∈ S then w ⟨i,hi⟩ else 0
  have he (i : S) : F (b i) = w i := dite_eq_left i.property
  have hf : Weak l F w₀ := by
    obtain ⟨D,hD⟩ := hw.1
    refine ⟨⟨D,?_⟩,fun a => ?_⟩
    · filter_upwards [hS,eventually_comap.mp hD] with i hi hj
      rw [show F i = w ⟨i,hi⟩ from dite_eq_left hi]
      exact hj ⟨i,hi⟩ rfl
    · apply (tendsto_comap'_iff hr).mp
      exact (hw.2 a).congr fun i => congrArg (fun z =>
        ⟪z,Spherical.point (k (b i)) (δ (b i)) a⟫) (he i).symm
  exact ((h.test hf).comp hb).congr fun i => congrArg (fun z => ⟪v (b i),z⟫) (he i)

open Reference

variable {A : Type} [Fintype A] {V : I → Reader A} {V₀ : Reader A}

theorem Reflection.Tests.restrict (h : Reflection.Tests l P V Q V₀)
    (hr : Set.range (Subtype.val : S → I) ∈ l) :
    Reflection.Tests (comap (Subtype.val : S → I) l) (P ∘ Subtype.val) (V ∘ Subtype.val) Q V₀ := by
  intro n g f hg u
  let G : I → Word A n → ℝ := fun i => if hi : i ∈ S then g ⟨i,hi⟩ else f
  have he (i : S) : G i.val = g i := dite_eq_left i.property
  have ht : Tendsto G l (𝓝 f) := by
    apply (tendsto_comap'_iff hr).mp
    simpa only [Function.comp_def,he] using hg
  refine ((h ht u).comp (tendsto_comap (f := (Subtype.val : S → I)))).congr fun i => ?_
  simp only [Function.comp_apply,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
