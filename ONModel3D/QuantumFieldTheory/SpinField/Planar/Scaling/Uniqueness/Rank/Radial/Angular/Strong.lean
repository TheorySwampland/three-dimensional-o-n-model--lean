module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Continuity

/-! Continuity on the word domain and a local uniform estimate imply
strong convergence at every collision-free placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

variable {X : Type*} {l : Filter X} {z : Config 2 n} {w : X → Config 2 n}

theorem Profile.strong (r : Profile K Δ) (hn : n ≤ 4) (q : Fin n → Bool)
    (hw : ∀ x, Place s (w x)) (hz : Place s z) (ht : Tendsto w l (𝓝 z))
    (A : ∀ x, Action K Δ ((hw x).slice q)) (B : Action K Δ (hz.slice q)) (v : Magnetic K Δ) :
    Tendsto (fun x => (A x).map v) l (𝓝 (B.map v)) := by
  obtain ⟨C,hC,hu⟩ := uniform Δ hn q hw hz ht
  have hb : ∀ᶠ x in l, ‖(A x).map‖ ≤ price Δ C (fun _ : Fin n => 1) :=
    hu.mono fun x hx => r.bound (A x) hC hx
  have hm (u) (h : u ∈ Set.range fun a : Sheet => a.value K Δ) :
      Tendsto (fun x => (A x).map u) l (𝓝 (B.map u)) := by
    obtain ⟨a,rfl⟩ := h
    exact act_limit r.geometry q hw hz ht A B a
  have he := on_span (fun x => (A x).map) B.map hb hm ((region K Δ).starProjection_apply_mem v)
  simpa only [fun x => (A x).restrict v,B.restrict] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
