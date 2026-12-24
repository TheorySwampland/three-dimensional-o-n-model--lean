module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Label.Result

/-! The two uses of the separated insertion theorem in the charge
criterion. Odd encounter lists leave two ordinary ends of the same
sign. In the fourth moment of a harmonic sum all ends are doubled. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm
open Label (Far)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem odd_le (hν : IsFreeBoundaryState β ν) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) (X Y : List Site) (a c : Site),
      X.length + Y.length = m → X.length + 1 = Y.length →
      (X++Y).Pairwise (Far l) → (∀ x ∈ X++Y, Far l x a ∧ Far l x c) →
      corr ν ((labels X / labels Y)^2 * (XY.evaluation a * XY.evaluation c)) ≤
        C * Real.sqrt (harmonic ν l)^m * magnetic ν l := by
  obtain ⟨C,hC,h⟩ := Label.separated hν m 2
  refine ⟨C,hC,fun l X Y a c hm hn hf hd => ?_⟩
  have hv : Label.Admissible l X Y [.fixed a,.fixed c] [] := by
    refine ⟨⟨hf,?_,by simp,by simp [Label.Ordinary]⟩,?_⟩
    · intro x hx b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl|rfl
      · exact (hd x hx).1
      · exact (hd x hx).2
    · simp only [List.length_cons,List.length_nil]
      omega
  have hu := h l X Y [a,c] [] hm rfl hv
  simpa only [Label.doubles, labels_cons, labels_nil, mul_one, div_one, Label.cost,
    Real.sq_sqrt (magnetic_pos hν l).le,mul_assoc] using hu

theorem four_double_le (hν : IsFreeBoundaryState β ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (l : ℕ) (x y u v : Site),
      [x,y,u,v].Pairwise (Far l) → doublePair ν x y u v ≤ C * harmonic ν l ^ 2 := by
  obtain ⟨C,hC,h⟩ := Label.separated hν 4 0
  refine ⟨C,hC,fun l x y u v hf => ?_⟩
  have hv : Label.Admissible l [x,y] [u,v] [] [] :=
    ⟨⟨hf,by simp,by simp,by simp [Label.Ordinary]⟩,rfl⟩
  have hu := h l [x,y] [u,v] [] [] rfl rfl hv
  simp only [Label.doubles, labels_cons, labels_nil, mul_one, div_one, Label.cost,
    pow_zero] at hu
  rw [show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (harmonic_pos hν _).le] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole
