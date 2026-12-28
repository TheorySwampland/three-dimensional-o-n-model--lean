module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Polarization.Product

/-! Polarization survives the two successive limits. The admissible
width threshold may depend on the matrix chosen in a slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Polarization

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open ScalarStressKernel
open Fixed Fixed.Construction
open Fixed.Shell.Visitor (physical width ratio)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B r : ℝ} {m n : ℕ}

/-- First take the lattice limit at fixed physical width, then the
physical width limit. -/
def Iterated (F : ℝ → ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ᶠ t in 𝓝[>] (0:ℝ), Tendsto (F t) atTop (𝓝 (g t))) ∧
    Tendsto g (𝓝[>] 0) (𝓝 c)

variable {F G : ℝ → ℕ → ℝ} {c d : ℝ}

theorem Iterated.unique (h : Iterated F c) (h' : Iterated G d)
    (he : ∀ t k, F t k = G t k) : c = d := by
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨g,hg,hd⟩ := h'
  refine tendsto_nhds_unique hc (hd.congr' ?_)
  filter_upwards [hf,hg] with t ht ht'
  exact tendsto_nhds_unique ht' (ht.congr (he t))

theorem Iterated.add (h : Iterated F c) (h' : Iterated G d) :
    Iterated (fun t k => F t k + G t k) (c+d) := by
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨g,hg,hd⟩ := h'
  exact ⟨_, (hf.and hg).mono fun _ h => h.1.add h.2, hc.add hd⟩

theorem Iterated.smul (h : Iterated F c) (d : ℝ) :
    Iterated (fun t k => d • F t k) (d • c) := by
  obtain ⟨f,hf,hc⟩ := h
  exact ⟨_, hf.mono fun _ h => h.const_smul d, hc.const_smul d⟩

theorem Iterated.zero : Iterated (fun _ _ => 0) 0 :=
  ⟨fun _ => 0, Eventually.of_forall fun _ => tendsto_const_nhds, tendsto_const_nhds⟩

theorem iterated (hL : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n),
      Function.Injective v → LatticeLimit ν z Δ B l v)
    (hW : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n),
      Function.Injective v → WidthLimit ν z Δ B l v)
    (l : Fin n → Fin 2 ⊕ Tensor) {v : Config 2 n} (hv : Function.Injective v) :
    Iterated (fun t k => product ν z Δ B t k l (meshSite k ∘ v))
      (Multiple.kernel ν z Δ B n l v) := by
  refine ⟨fun t => read ν z Δ B t n l v, ?_, hW n l v hv⟩
  filter_upwards [hL n l v hv] with t ht
  exact ht _ (tendsto_meshConfig v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Polarization

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Fixed.Construction Polarization
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {Δ B : ℝ}

theorem kernel_polarized
    (hL : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n),
      Function.Injective v → LatticeLimit ν z Δ B l v)
    (hW : ∀ n (l : Fin n → Fin 2 ⊕ Tensor) (v : Config 2 n),
      Function.Injective v → WidthLimit ν z Δ B l v) :
    IsPolarized (Multiple.kernel ν z Δ B) := by
  intro n l v hv i
  dsimp only
  rw [Function.update_eq_self]
  have hh (A : Tensor) := iterated hL hW (Function.update l i (.inr A)) hv
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro A D
    exact (hh (A + D)).unique ((hh A).add (hh D))
      fun t k => (product_linear z Δ B t k l _ i ν).map_add A D
  · intro c A
    exact (hh (c • A)).unique ((hh A).smul c)
      fun t k => (product_linear z Δ B t k l _ i ν).map_smul c A
  · intro A
    exact (hh A.transpose).unique (hh A) fun t k => product_transpose z Δ B t k l _ i ν A
  exact (hh 1).unique Iterated.zero fun t k => product_trace z Δ B t k l _ i ν

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
