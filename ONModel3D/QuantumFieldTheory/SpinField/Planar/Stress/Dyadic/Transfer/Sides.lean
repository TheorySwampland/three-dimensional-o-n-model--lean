module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.LongMean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Spin

/-! The annular input can be stated directly in terms of conditional
variation. The two sides may be exchanged before choosing the
separated index of a triple. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) (ν : Grid.Law) (r : ℕ)
    {ω : Sample} {k : Label} {S : Finset Label} {E : ℝ}

/-- Mean variation for the retained table on two physical sets. -/
def meanTV (ω : Sample) (k : Label) (S : Finset Label) (A B : Finset Site) :=
  ∫ η, Height.Endpoint.tv ν ((N.family W ν r ω k (!k.1) S).signal
    (Height.level N.k N.D η)) A B ∂Height.law.toMeasure

theorem meanTV_symm (ω : Sample) (k : Label) (S : Finset Label) (A B : Finset Site) :
    N.meanTV W ν r ω k S A B = N.meanTV W ν r ω k S B A := by
  refine integral_congr_ae (.of_forall fun η => ?_)
  exact Height.Endpoint.tv_symm ν ((N.family W ν r ω k (!k.1) S).signal_measurable
    (Height.level N.k N.D η)) A B

def ShellTV (ω : Sample) (k : Label) (S : Finset Label) (E : ℝ) : Prop :=
  ∀ i ∈ N.cut ω k, ∀ δ, shellScale δ →
    N.meanTV W ν r ω k S (N.band r ω i δ true) (N.band r ω i δ false) ≤ E

theorem splitTest_of_tv (s : ↥S) (n : ℕ) (hb : N.ShellTV W ν r ω k S E) :
    N.SplitTest W ν r ω k S s n E := by
  intro i hi δ hδ side q l ha ht
  have h := hb i hi δ hδ
  refine N.layer_distance_tv W ν r ω k (!k.1) S s q l ha ht ?_
  cases side
  · exact (N.meanTV_symm W ν r ω k S _ _).trans_le h
  exact h

theorem self_zone (ω : Sample) (i : Label) :
    N.footprint r ω i ⊆ N.zone r ω i true := by
  intro x hx
  exact (N.inner_zone _ _ _ _).mpr ⟨(N.mem_footprint.mp hx).1,N.footprint_self r ω i hx⟩

theorem spinTV_of_mean {d : ℝ}
    (hn : ∀ i ∈ N.cut ω k,
      N.meanTV W ν r ω k (N.enlarged ω k) (N.zone r ω i true) (cubeWall r) +
      N.meanTV W ν r ω k (N.patch ω k) (N.zone r ω i true) (cubeWall r) ≤ d)
    (hf : N.meanTV W ν r ω k (N.patch ω k) (N.zone r ω k false) (N.zone r ω k true) ≤ d) :
    N.SpinTV W ν r (!k.1) ω k d := by
  intro j
  by_cases hj : j.val ∈ N.cut ω k
  · exact Or.inl ⟨N.zone r ω j true, N.self_zone r ω j, hn j hj⟩
  refine Or.inr ⟨N.zone r ω k false, N.zone r ω k true, ?_, N.self_zone r ω k, hf⟩
  intro x hx
  exact (N.outer_zone _ _ _ _).mpr ⟨(N.mem_footprint.mp hx).1, N.omitted_outside hj hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
