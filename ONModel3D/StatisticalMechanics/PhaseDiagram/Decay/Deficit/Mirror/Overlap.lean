module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Forward

/-! The decomposition and support of the full corrected overlap, deficit-mirror.md, L2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror

open Finset

open MeasureTheory

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p : ℤ} {K R g W k B : ℕ} {b ε : ℝ} {a : ℤ → ℝ} {S : Fin B → Finset Site}
  {o : Fin B → Site} {w d : Fin B → ℕ} {E : Fin B → Site → Site → ℝ}

/-- One side of the correction. -/
def correction (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R K : ℕ)
    (p : ℤ) (S : Fin B → Finset Site) (w : Fin B → ℕ) (E : Fin B → Site → Site → ℝ)
    (a : ℤ → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∑ l, forward i j ν R K p (S l) (w l) (E l) a σ

theorem correction_continuous : Continuous (correction i j ν R K p S w E a) :=
  continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => continuous_const.mul (continuous_finsetSum _
      fun m _ => continuous_const.mul (doublet_continuous x y m))

theorem correction_support (h : Layers p g W R k ε b o S w d E) :
    DependsOn (correction i j ν R K p S w E a) {x | p + g ≤ x 0} := by
  intro σ τ he
  refine sum_congr rfl fun l _ => forward_support (h.range l) fun x hx => he x ?_
  exact (add_le_add_right (Int.ofNat_le.2 (h.depth l).1) p).trans hx

theorem overlap_split (h : Layers p g W R k ε b o S w d E) (ha : Shift K b a)
    (σ : SpinConfiguration N) :
    overlap i j ν R K p S w E a σ =
      (∑ l, ∑ z ∈ S l, projected i j ν R (S l) (E l) z σ *
        projected i j ν R (S l) (E l) z (flip p σ)) +
      correction i j ν R K p S w E a σ + correction i j ν R K p S w E a (flip p σ) := by
  rw [overlap_sum, correction, correction, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  have hl := h.projection ha.one_le l
  rw [layer_split hl ha, projected_pair hl (h.full l)]

theorem flip_twice (p : ℤ) (σ : SpinConfiguration N) : flip p (flip p σ) = σ :=
  funext fun x => congrArg σ (reflect_twice p x)

theorem overlap_flip (h : Layers p g W R k ε b o S w d E) (ha : Shift K b a)
    (σ : SpinConfiguration N) :
    overlap i j ν R K p S w E a (flip p σ) = overlap i j ν R K p S w E a σ := by
  rw [overlap_split h ha, overlap_split h ha, flip_twice, add_right_comm]
  exact congrArg (fun t => t + _ + _) (sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => mul_comm _ _)

theorem overlap_continuous : Continuous (overlap i j ν R K p S w E a) :=
  continuous_finsetSum _ fun _ _ => layer_continuous

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror
end
