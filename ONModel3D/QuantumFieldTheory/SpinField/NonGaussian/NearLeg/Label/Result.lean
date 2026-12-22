module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label.Transfer

/-! Uniform induction for the one-far-leg bound in residence-power.md
(4). The constant depends only on the number of labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label

open MeasureTheory StatisticalMechanics.PhaseDiagram Bridge.Arm Dipole

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {D : Domain} {X Y : List Site}
    {r B C : ℝ} {w : Site → ℝ} {M m n : ℕ}

private theorem successor (hν : IsFreeBoundaryState betaChi ν) (e : Estimate ν D w r B M)
    (g : Previous ν D w B m n C) (hM : m+1 ≤ M) :
    Level ν D w B (m+1) n (max C (2 * (2*(m:ℝ)+n) * C^2)) := by
  intro X Y P N hm hn h hb
  cases X with
  | cons x X =>
    exact Bound.mono e (positive_bound hν e g hM h
      (by rw [List.length_cons] at hm; omega) hn hb) (le_max_right _ _)
  | nil =>
    cases Y with
    | cons y Y =>
      exact Bound.mono e (positive_bound hν e g hM h.flip
        (by simp only [List.length_cons,List.length_nil] at hm ⊢; omega)
        (by omega) hb.symm).flip (le_max_right _ _)
    | nil =>
      exact Bound.mono e (g.level _ _ _ _ (by simp) (by omega) h hb) (le_max_left _ _)

theorem uniform (m n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {D w r B M},
      IsFreeBoundaryState betaChi ν → Estimate ν D w r B M → m ≤ M → Level ν D w B m n C := by
  induction m generalizing n with
  | zero =>
    exact ⟨n.factorial,by exact_mod_cast Nat.factorial_pos n,
      fun hν e _ => base_level hν e n⟩
  | succ m ih =>
    obtain ⟨C,hC,h⟩ := ih (n+2*m+4)
    exact ⟨_,hC.trans (le_max_left _ _),fun hν e hM =>
      successor hν e ⟨hC,h hν e (by omega)⟩ hM⟩

theorem odd_estimate (m : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {D w r B},
      IsFreeBoundaryState betaChi ν → Estimate ν D w r B m →
      ∀ (X Y : List Site) (a b : Site), X.length + Y.length = m → X.length + 1 = Y.length →
        Layout D X Y [a,b] [] →
        corr ν ((labels X / labels Y)^2 * (XY.evaluation a * XY.evaluation b)) ≤
          C * B^m * w a * w b := by
  obtain ⟨C,hC,h⟩ := uniform m 2
  refine ⟨C,hC,?_⟩
  intro ν D w r B hν e X Y a b hm hd hl
  have hv := h hν e le_rfl X Y [a,b] [] hm.le le_rfl hl
    (by simp only [List.length_cons,List.length_nil]; omega)
  simp only [Bound,value,Dipole.Label.atSites,Dipole.Label.doubles,labels_cons,labels_nil,
    div_one,mul_one,cost,hm,price_cons,price_nil] at hv
  exact hv.trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.NearLeg.Label
