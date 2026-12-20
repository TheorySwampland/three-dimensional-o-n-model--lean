module

public import ONModel3D.StatisticalMechanics.CenterKernel.Slab
public import ONModel3D.StatisticalMechanics.Prism.Restriction

/-! The common fixed central window for both column comparisons,
center-plane/record.md, lines 58–79 and center-kernel/durable.md, lines 3–30. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.CenterKernel

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ} {B D S U V Γ : Finset Site}
    {μ ν ρ : ProbabilityMeasure (SpinConfiguration N)}

open LayerChain Prism

def pair (k : Fin 3) (a : ℤ) (F G : C(Pattern N S,ℝ)) : C(SpinConfiguration N,ℝ) :=
  ⟨fun σ => F (shiftRead S (Pi.single k a) σ) * G (shiftRead S (Pi.single k (a+1)) σ),
    (F.continuous.comp (continuous_shiftRead _ _)).mul
      (G.continuous.comp (continuous_shiftRead _ _))⟩

theorem pair_apply (k : Fin 3) (a : ℤ) (F G : C(Pattern N S,ℝ)) (σ : SpinConfiguration N) :
    pair k a F G σ =
      F (shiftRead S (Pi.single k a) σ) * G (shiftRead S (Pi.single k (a+1)) σ) := rfl

theorem pair_one {k : Fin 3} {L : ℕ} (hL : 1 ≤ L) (m : Mode)
    (hS : S ⊆ face k L) (F G : C(Pattern N S,ℝ)) :
    DependsOn (⇑(pair k 0 F G)) (region k L m 1 : Set Site) := by
  have hl (t : ℤ) (ht : t = 0 ∨ t = 1) : level k S t ⊆ region k L m 1 := by
    intro x hx
    have hf : ∀ y ∈ S, y k = 0 := fun y hy => face_flat _ _ _ (hS hy)
    obtain ⟨hx',hx⟩ := (mem_level_iff hf).mp hx
    refine mem_slab.mpr ⟨?_,by omega,hS hx⟩
    cases m <;> simp only [lower] <;> omega
  intro σ τ he
  have h (t : ℤ) (ht : t = 0 ∨ t = 1) : rowAt k S t σ = rowAt k S t τ :=
    depends_rowAt _ _ _ (fun x hx => he x (hl t ht hx))
  exact congrArg₂ (· * ·) (congrArg F (h 0 (.inl rfl))) (congrArg G (h 1 (.inr rfl)))

def offset (k : Fin 3) (F G : C(Pattern N S,ℝ))
    (μ : ProbabilityMeasure (SpinConfiguration N)) :=
  (∫ σ, pair k (-1) F G σ ∂μ.toMeasure) - ∫ σ, pair k 0 F G σ ∂μ.toMeasure

theorem continuous_offset (k : Fin 3) (F G : C(Pattern N S,ℝ)) :
    Continuous (offset k F G) :=
  (ProbabilityMeasure.continuous_integral_continuousMap (pair k (-1) F G)).sub
    (ProbabilityMeasure.continuous_integral_continuousMap (pair k 0 F G))

end QFTModel.ONModel3D.StatisticalMechanics.CenterKernel
end
