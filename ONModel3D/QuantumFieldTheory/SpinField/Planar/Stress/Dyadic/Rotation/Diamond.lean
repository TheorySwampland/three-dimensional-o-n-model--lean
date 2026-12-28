module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Diamond.Value

/-!
# Joint continuation along the axial imaginary segment

The target neighborhood is uniform in the compact transverse parameter.
The two separate extensions require no global bound on their strip.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond

open Set Complex Filter
open scoped Topology

variable {b : ℝ} {P : Set ℝ} {f : ℝ → ℝ → ℂ}

theorem extend (hf : Slice f) (hf' : Slice (Function.swap f)) (hb : 0 < b)
    (hP : IsCompact P) (hπ : P ⊆ Ioo 0 (2*Real.pi))
    (hs : ∀ p ∈ P, Real.cosh b + Real.cos p < 2) :
    ∃ (U : Set ℂ) (G : ℂ → ℝ → ℂ), IsOpen U ∧
      (∀ t ∈ Icc 0 b, (t:ℂ)*I ∈ U) ∧ ContinuousOn (Function.uncurry G) (U ×ˢ P) ∧
      (∀ p ∈ P, DifferentiableOn ℂ (fun z => G z p) U) ∧
      ∀ᶠ q : ℝ in 𝓝 0, ∀ p ∈ P, G q p = f (q+p) (q-p+2*Real.pi) := by
  obtain ⟨ε,U,he,he',hU,hu,h⟩ := tube hP hπ hs
  let G := fun q p => value ε f (east q p,west q p)
  refine ⟨U,G,hU,hu,?_,?_,?_⟩
  · have ht : Continuous (fun u : ℂ × ℝ => (east u.1 u.2,west u.1 u.2)) := by
      unfold east west
      fun_prop
    rintro ⟨q,p⟩ ⟨hq,hp⟩
    obtain ⟨hl,hr⟩ := h q hq p hp
    exact ((value_diff hf hf' he he' hl hr).continuousAt.comp
      (f := fun u : ℂ × ℝ => (east u.1 u.2,west u.1 u.2))
      (x := (q,p)) ht.continuousAt).continuousWithinAt
  · intro p hp q hq
    obtain ⟨hl,hr⟩ := h q hq p hp
    have ht : DifferentiableAt ℂ (fun q => (east q p,west q p)) q := by
      unfold east west
      fun_prop
    exact ((value_diff hf hf' he he' hl hr).comp (f := fun z => (east z p,west z p)) q ht).differentiableWithinAt
  · have h₀ : ((0:ℝ):ℂ) ∈ U := by simpa using hu 0 ⟨le_rfl,hb.le⟩
    filter_upwards [continuous_ofReal.continuousAt.eventually (hU.mem_nhds h₀)] with q hq p hp
    obtain ⟨hl,hr⟩ := h q hq p hp
    have h₁ : east q p = ((q+p:ℝ):ℂ) := by simp [east]
    have h₂ : west q p = ((q-p+2*Real.pi:ℝ):ℂ) := by simp [west]
    rw [h₁] at hl
    rw [h₂] at hr
    unfold G
    rw [h₁,h₂]
    exact value_real hf hf' he he' hl hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Diamond
end
