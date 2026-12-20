module

public import ONModel3D.StatisticalMechanics.Lateral.Block

/-! The antisymmetric reading of ising-ii/lateral.md, lines 7–16,
and os/vector/surface.md, lines 73–88. The origin refers to the
bottom endpoint of the chosen bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Lateral

open Filter MeasureTheory
open scoped Topology

open Prism Prism.Spectrum LayerChain

variable {N : ℕ+} {S B : Finset Site} {k : Fin 3} {β : ℝ}
  {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def probe (β : ℝ) (k : Fin 3) (a d : C(Pattern N S,ℝ)) : C(SpinConfiguration N,ℝ) :=
  readTest k (anti β a d) 0

theorem probe_apply (β : ℝ) (k : Fin 3) (a d : C(Pattern N S,ℝ))
    (σ : SpinConfiguration N) :
    probe β k a d σ = insertion β a d (shiftRead S 0 σ,shiftRead S (Pi.single k 1) σ) -
      insertion β d a (shiftRead S 0 σ,shiftRead S (Pi.single k 1) σ) := by
  rw [probe,readTest_apply,Pi.single_zero,zero_add]
  rfl

theorem insertion_swap (β : ℝ) (a d : C(Pattern N S,ℝ)) (x y : Pattern N S) :
    insertion β a d (y,x) = insertion β d a (x,y) := by
  rw [insertion_apply,insertion_apply,kernel_symm β y,mul_comm]

def window (k : Fin 3) (S : Finset Site) : Finset Site :=
  S ∪ move (Pi.single k 1) S

theorem depends_probe (β : ℝ) (k : Fin 3) (a d : C(Pattern N S,ℝ)) :
    DependsOn (⇑(probe β k a d)) (window k S : Set Site) := by
  intro σ τ he
  have h₀ : shiftRead S 0 σ = shiftRead S 0 τ := by
    rw [shiftRead_zero,shiftRead_zero]
    exact funext fun x => he _ (Finset.mem_union_left _ x.property)
  have h₁ : shiftRead S (Pi.single k 1) σ = shiftRead S (Pi.single k 1) τ := by
    funext x
    apply he
    apply Finset.mem_union_right
    rw [add_comm]
    exact (mem_move _ _).mpr x.property
  rw [probe_apply,probe_apply,h₀,h₁]

def response (μ : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N,ℝ))
    (x : Site) : ℝ := ∫ σ, F σ ∂(translate x μ).toMeasure

theorem response_eq (μ : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N,ℝ))
    (x : Site) : response μ F x = ∫ σ, F (shift x σ) ∂μ.toMeasure :=
  integral_translate x μ F.continuous

theorem response_translate (μ : ProbabilityMeasure (SpinConfiguration N))
    (F : C(SpinConfiguration N,ℝ)) (x y : Site) :
    response (translate x μ) F y = response μ F (x+y) := by
  rw [response,response,translate_add]

theorem response_periodic {a : Site} (ha : translate a μ = μ) (F : C(SpinConfiguration N,ℝ))
    (x : Site) : response μ F (a+x) = response μ F x := by
  rw [← response_translate,ha]

theorem continuous_response (F : C(SpinConfiguration N,ℝ)) (x : Site) :
    Continuous (fun μ => response μ F x) :=
  (ProbabilityMeasure.continuous_integral_continuousMap F).comp (continuous_translate x)

def Sparse (μ : ProbabilityMeasure (SpinConfiguration N)) (F : C(SpinConfiguration N,ℝ)) : Prop :=
  Tendsto (fun L : ℕ => (∑ x ∈ box L, response μ F x ^ 2) / (L:ℝ)^2) atTop (𝓝 0)

end QFTModel.ONModel3D.StatisticalMechanics.Lateral
end
