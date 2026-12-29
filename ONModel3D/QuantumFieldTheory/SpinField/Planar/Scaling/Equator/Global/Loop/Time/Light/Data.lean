module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Bracket

/-! # Simultaneous recovery by a pair of complex matrix families -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light

open Filter MeasureTheory Set
open UniqueCFT.Entropy
open Kosaki Mutual PulseWord.Algebra
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B P Q X : VonNeumannAlgebra H}
    {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {l : Filter ι} {ρ : ∀ i, Matrix (I i × J i) (I i × J i) ℝ}

open scoped Kronecker
open Lift

theorem Strong.of_moments (h : ∀ u : Trial A B,
    ∃ (X : ∀ i, Fin u.n → Matrix (I i) (I i) ℂ) (Y : ∀ i, Fin u.n → Matrix (J i) (J i) ℂ),
      Moments l ρ Ω u X Y) : Strong l ρ Ω A B := by
  rintro _ ⟨u,rfl⟩ ε hε
  obtain ⟨X,Y,ht⟩ := h u
  filter_upwards [Metric.tendsto_nhds.mp ht.converge ε hε] with i hi
  refine ⟨_,triple_mem (ρ i) (∑ j, X i j ⊗ₖ Y i j),?_⟩
  rw [dist_comm,sum_triple]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light
end
