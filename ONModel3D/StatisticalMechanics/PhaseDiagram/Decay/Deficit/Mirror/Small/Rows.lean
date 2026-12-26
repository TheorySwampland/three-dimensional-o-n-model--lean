module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Past
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Layout

/-! Conditional expectation commutes with the row kernels. The position sets are allowed to vary with the slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small

open Finset

open Table.Partition
open MeasureTheory

variable {B f n g W R k K : ℕ} {ε b : ℝ} {A : Layout B f}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

variable {β : ℝ} {p : ℤ} {S : Fin f → Finset Site} {u : Fin f → Site} {d : Fin f → ℕ}
  {H : Fin f → Site → Site → ℝ} {y : Fin f → Site}

def reading (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (u : Fin f → Site) (d : Fin f → ℕ) (H : Fin f → Site → Site → ℝ)
    (y : Fin f → Site) (σ : SpinConfiguration N) : ℝ :=
  rows u d H (fun x => appellAt i j ν R x σ) y

def prediction (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (p : ℤ) (u : Fin f → Site) (d : Fin f → ℕ) (H : Fin f → Site → Site → ℝ)
    (y : Fin f → Site) (σ : SpinConfiguration N) : ℝ :=
  rows u d H (fun x => appellPast i j ν R p x σ) y

theorem reading_continuous : Continuous (reading i j ν R u d H y) := by
  unfold reading rows
  exact continuous_finsetSum _ fun x _ => continuous_const.mul (appell_continuous x)

theorem reading_support (hu : ∀ e, ∀ x ∈ S e, p ≤ x 0)
    (hc : ∀ e, ∀ x ∈ S e, cell (u e) (d e) x ⊆ S e) (hy : y ∈ Fintype.piFinset S) :
    DependsOn (reading i j ν R u d H y) {x : Site | p ≤ x 0} := by
  intro σ τ he
  unfold reading rows
  refine sum_congr rfl fun x hx => congrArg _ ?_
  have hh (e : Fin f) : σ (x e) = τ (x e) :=
    he _ (hu e _ (hc e _ (Fintype.mem_piFinset.1 hy e) (Fintype.mem_piFinset.1 hx e)))
  unfold appellAt Tensor.appell Tensor.corrected
  refine sum_congr rfl fun _ _ => congrArg (· * _) (prod_congr rfl fun e _ => ?_)
  simp only [signalAt, amp, hh]

theorem cond_rows (p : ℤ) (y : Fin f → Site) :
    condExp (past N p) ν.toMeasure (reading i j ν R u d H y) =ᵐ[ν.toMeasure]
      prediction i j ν R p u d H y := by
  let U := Fintype.piFinset fun e => cell (u e) (d e) (y e)
  let w := fun x : Fin f → Site => ∏ e, H e (y e) (x e)
  have he : reading i j ν R u d H y = ∑ x ∈ U, w x • appellAt i j ν R x := by
    funext σ
    rw [Finset.sum_apply]
    rfl
  have hi (x) (_ : x ∈ U) : Integrable (w x • appellAt i j ν R x) ν.toMeasure :=
    ((appell_continuous x).const_smul (w x)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hh (x : Fin f → Site) := condExp_smul (μ := ν.toMeasure) (w x) (appellAt i j ν R x) (past N p)
  rw [he]
  refine (condExp_finsetSum hi _).trans ?_
  filter_upwards [ae_all_iff.2 hh] with σ hσ
  rw [Finset.sum_apply]
  exact sum_congr rfl fun x _ => hσ x

theorem prediction_sq (p : ℤ) (y : Fin f → Site) :
    Integrable (fun σ => prediction i j ν R p u d H y σ ^ 2) ν.toMeasure := by
  have hr : MemLp (reading i j ν R u d H y) 2 ν.toMeasure :=
    reading_continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  exact ((hr.condExp (m := past N p) one_le_two).ae_eq (cond_rows p y)).integrable_sq

theorem pair_rows (h : Threshold.BoundaryState β ν) (hu : ∀ e, ∀ x ∈ S e, p ≤ x 0)
    (hc : ∀ e, ∀ x ∈ S e, cell (u e) (d e) x ⊆ S e) (hy : y ∈ Fintype.piFinset S) :
    (∫ σ, reading i j ν R u d H y σ * reading i j ν R u d H y (flip p σ) ∂ν.toMeasure) =
      ∫ σ, prediction i j ν R p u d H y σ ^ 2 ∂ν.toMeasure := by
  rw [pairing h reading_continuous (reading_support hu hc hy)]
  refine integral_congr_ae ?_
  filter_upwards [cond_rows (i := i) (j := j) (ν := ν) (R := R) (u := u) (d := d) (H := H) p y]
    with σ he
  rw [he]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small
end
