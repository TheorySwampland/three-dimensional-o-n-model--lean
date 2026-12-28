module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Packet

/-! Both signed Ward tables reduce to a constant and one continuous
tensor-valued magnetic test at the origin. All spatial labels and
all marked slots have been summed before taking any norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local

open Critical NonGaussian MeasureTheory
open Selection.Observation.Estimate
open Selection.Observation.Estimate renaming weight → testWeight

variable {n r : ℕ}

def word (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (D : Finset Site)
    (l : Fin n → Fin 2) (f : Fin n → RealTest) (H M : ℕ) : Probe :=
  ∑ k, ∑ i, ∑ j, ∑ y ∈ box M,
    signed D (mask (samples ν a f) k (fun z => Ward.potential a H z i j y)) l ν i j y

def pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (D : Finset Site)
    (l : Fin 2 → Fin 2) (s : Spacing) (p : RealTest) (q : ℕ)
    (J : (Fin 2 → Site) → ℕ) (M : ℕ) : Probe :=
  ∑ k, ∑ i, ∑ j, ∑ y ∈ box M, ∑ z ∈ D, signed D
    (pinned (samples ν a (fun _ => Tail.truncate s p)) (fun x =>
      Contact.retained q x * Ward.potential a (J x) (x k) i j y) z) l ν i j y

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a s : Spacing} {C : ℝ}
    {D : Finset Site} {U : Discrete.Raw} {p : RealTest} {f : Fin n → RealTest}

theorem trace_word (l : Fin n → Fin 2) (H M : ℕ) :
    Probe.trace (word ν a D l f H M) = 0 := by
  simp only [word, Probe.trace_sum, trace_signed, Finset.sum_const_zero]

theorem trace_pair (l : Fin 2 → Fin 2) (q : ℕ) (J : (Fin 2 → Site) → ℕ) (M : ℕ) :
    Probe.trace (pair ν a D l s p q J M) = 0 := by
  simp only [pair, Probe.trace_sum, trace_signed, Finset.sum_const_zero]

theorem aggregate_word (hν : IsFreeBoundaryState betaChi ν)
    (hU : Stress.Fixed.Construction.Mesh.Local ν U r C)
    (hs : Supported D (samples ν a f)) (H : ℕ) (l : Fin n → Fin 2) (M : ℕ) :
    Ward.total ν a U l (testWeight ν a f) (fun _ => H) M =
      Probe.evaluate hU (word ν a D l f H M) := by
  simp only [Ward.total, Ward.tested_word hν hU hs, word, map_sum,
    evaluate_signed _ _ _ hν hU]

theorem aggregate_pair (hν : IsFreeBoundaryState betaChi ν)
    (hU : Stress.Fixed.Construction.Mesh.Local ν U r C)
    (hs : Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p)))
    (q : ℕ) (J : (Fin 2 → Site) → ℕ) (l : Fin 2 → Fin 2) (M : ℕ) :
    Ward.total ν a U l (Tail.pairWeight ν a s p q) J M =
      Probe.evaluate hU (pair ν a D l s p q J M) := by
  simp only [Ward.total, Ward.tested_pair hν hU hs, pair, map_sum,
    evaluate_signed _ _ _ hν hU]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local
end
