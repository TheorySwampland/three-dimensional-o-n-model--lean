module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Cover

/-!
# A single majorant for all choices of signs

The finite choice can be made after observing the exterior wall.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open QFTInfra.LatticeMaximalCorrelation (shift)
open StatisticalMechanics (move mem_move)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s k : ℕ}
  {X Y H : Observable} {A B C K p : ℝ}


open Displacement.Report (wall)
open StatisticalMechanics (updateLaw)

variable {ι : Type} [Fintype ι] {F : ι → Observable} {b : ℕ}

structure Band (r : ℕ) (B : ℝ) (F : ι → Observable) : Prop where
  source : ∀ i, Local r (F i)
  uniform : ∀ w : ι → ℝ, (∀ i, |w i| ≤ 1) → normMoment r 12 (∑ i, w i • F i) ≤ B

theorem Band.enlarge (h : Band r B F) (hC : Costs b C A) (hr : b ≤ r) (hs : r ≤ s) :
    Band s (C*B) F := by
  refine ⟨fun i => (h.source i).mono hs, fun w hw => ?_⟩
  have ht : 0 < r := lt_of_lt_of_le (by decide : 0 < 2) (hC.lower.trans hr)
  have hl : Local r (∑ i, w i • F i) := Local.sum fun i _ => (h.source i).smul _
  have hu := WallGate.cube_comparison (hC.inner r hr) hC.pos ht hs
    (hl.magnitude 12).bounded (hl.magnitude 12).depends
  simp only [magnitude, abs_pow, abs_abs] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left (h.uniform w hw) hC.pos.le)

theorem wall_linear (s : ℕ) (hF : ∀ i, IsBoundedObservable (F i))
    (w : ι → ℝ) (ω : SpinConfiguration 2) :
    wall s (∑ i, w i • F i) ω = ∑ i, w i * wall s (F i) ω := by
  simp only [wall, gibbsAverage, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [integral_finsetSum _ (fun i _ => ((hF i).integrable _).const_mul (w i))]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

theorem wall_coeff (a : ℝ) (s : ℕ) (X : Observable) :
    wall s (a • X) = a • wall s X := by
  funext ω
  simp only [wall, gibbsAverage, Pi.smul_apply, smul_eq_mul, integral_const_mul]

theorem Band.common (h : Band r B F) (hC : Costs b C A) (hr : b ≤ r) (hs : 8*r < s) :
    ∃ H : Observable, Dominated r s (C*A*B) H ∧
      ∀ ω, (∑ i, |wall s (F i) ω|)^12 ≤ H ω := by
  classical
  let sign (e : ι → Bool) (i : ι) : ℝ := if e i then 1 else -1
  let Z (e : ι → Bool) := ∑ i, sign e i • F i
  have hz (e) : Local r (Z e) := Local.sum fun i _ => (h.source i).smul _
  have hw (e : ι → Bool) : ∀ i, |sign e i| ≤ 1 := by
    intro i
    unfold sign
    split <;> norm_num
  have hh (e) : Dominated r s (C*A*B) (power 24 (wall s (Z e))) := by
    refine hC.dominated hr hs (by decide) (hz e) ?_
    change (∫ ω, power (2*12) (Z e) ω ∂(freeCube r).toMeasure) ≤ B
    simp_rw [power_twice]
    exact h.uniform _ (hw e)
  obtain ⟨H,hH,he⟩ := Dominated.collect hh
  refine ⟨_,hH,fun ω => ?_⟩
  let e (i : ι) := decide (0 ≤ wall s (F i) ω)
  have ht (i) : sign e i * wall s (F i) ω = |wall s (F i) ω| := by
    simp only [sign, e, decide_eq_true_eq]
    split
    · rw [one_mul, abs_of_nonneg (by assumption)]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge (by assumption))]
  refine le_trans ?_ (he e ω)
  change _ ≤ power (2*12) (wall s (Z e)) ω
  unfold Z
  rw [power_twice, wall_linear _ (fun i => (h.source i).bounded)]
  simp only [ht]
  exact le_of_eq (by rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Posterior
end
