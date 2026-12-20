module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutWard
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! The two-ended cut inequality and its one-step contraction.
Use the unoriented sum of the endpoint correlations at each edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Infrared

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β : ℝ} {S : Finset Site} {a b : Site} {r : ℕ}

def edgeSum (ν : ProbabilityMeasure (SpinConfiguration N)) (a : Site) (e : LatticeBond) : ℝ :=
  spinTwoPoint ν (e.1-a) + spinTwoPoint ν (target e-a)

def mass (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) : ℝ :=
  ∑ e ∈ crossing (box r), edgeSum ν 0 e

def ratio (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) (r : ℕ) : ℝ :=
  2 * β * Real.exp 2 / (N:ℝ) * mass ν r

theorem continuous_mass (N : ℕ+) (r : ℕ) :
    Continuous (fun ν : ProbabilityMeasure (SpinConfiguration N) => mass ν r) :=
  continuous_finsetSum _ fun _ _ =>
    (continuous_spinTwoPoint N _).add (continuous_spinTwoPoint N _)

theorem continuous_ratio (N : ℕ+) (r : ℕ) : Continuous
    (fun p : ℝ × ProbabilityMeasure (SpinConfiguration N) => ratio p.1 p.2 r) :=
  (((continuous_fst.const_mul _).mul_const _).div_const _).mul
    ((continuous_mass N r).comp continuous_snd)

theorem mass_nonneg (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (r : ℕ) : 0 ≤ mass ν r :=
  Finset.sum_nonneg fun _ _ => add_nonneg (hg _) (hg _)

theorem ratio_nonneg (hb : 0 ≤ β) (hg : ∀ x, 0 ≤ spinTwoPoint ν x) (r : ℕ) :
    0 ≤ ratio β ν r := mul_nonneg (by positivity) (mass_nonneg hg r)

theorem crossing_ends {e : LatticeBond} (he : e ∈ crossing (box r)) :
    e.1 ∈ box (r+1) ∧ target e ∈ box (r+1) := by
  rcases mem_crossing.mp he with ⟨h,_⟩ | ⟨_,h⟩
  · exact ⟨Pressure.box_succ r h,(Pressure.step_mem_box_succ h e.2).1⟩
  · exact ⟨by simpa [target] using (Pressure.step_mem_box_succ h e.2).2,Pressure.box_succ r h⟩

/-- The common inputs in the cut inequality at a fixed temperature. -/
structure Bound (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  nonneg : ∀ x, 0 ≤ spinTwoPoint ν x
  cut : ∀ S : Finset Site, ∀ a ∈ S, ∀ b ∉ S,
    (N:ℝ) * spinTwoPoint ν (b-a) ≤
      β * Real.exp 2 * ∑ e ∈ crossing S, edgeSum ν a e * edgeSum ν b e

theorem FourBound.cut (hf : FourBound ν i j) (ht : IsTranslationInvariant ν)
    (hg : IsGibbsState β ν) (hs : IsSpinSymmetric ν) (h : i ≠ j)
    (hp : HasPositiveSpinMoments ν) (hb : 0 ≤ β) : Bound β ν := by
  refine ⟨hp.twoPoint_nonneg,?_⟩
  intro S a ha b hn
  let W (e : LatticeBond) :=
    ∫ σ, cross i j a b σ * Cut.current i j e.1 (target e) σ ∂ν.toMeasure
  let X (e : LatticeBond) := difference (speed S) e * W e
  have hw : spinTwoPoint ν (b-a) / (N:ℝ) = β * ∑ e ∈ crossing S, X e :=
    ward ht hg hs h ha hn
  have hu (e : LatticeBond) (he : e ∈ crossing S) :
      (N:ℝ)^2 * X e ≤ Real.exp 2 * (edgeSum ν a e * edgeSum ν b e) := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans ?_
    unfold X
    rw [abs_mul,abs_difference_crossing he,one_mul]
    exact hf.current hs h hp _ _ _ _
  calc
    _ = β * ((N:ℝ)^2 * ∑ e ∈ crossing S, X e) := by
      rw [mul_left_comm,← hw,sq,mul_assoc,mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := by
      rw [mul_assoc β (Real.exp 2)]
      apply mul_le_mul_of_nonneg_left _ hb
      rw [Finset.mul_sum,Finset.mul_sum]
      exact Finset.sum_le_sum hu

theorem Bound.step (h : Bound β ν) (hb : 0 ≤ β) (hx : b ∉ box r)
    {D : ℝ} (hD : ∀ x ∈ box (r+1), spinTwoPoint ν (x-b) ≤ D) :
    spinTwoPoint ν b ≤ ratio β ν r * D := by
  have h0 : (0:Site) ∈ box r := by simp [mem_box_norm]
  have ht := h.cut _ _ h0 b hx
  rw [sub_zero] at ht
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (N:ℝ))
  refine ht.trans ?_
  calc
    _ ≤ β * Real.exp 2 * ∑ e ∈ crossing (box r), edgeSum ν 0 e * (D+D) := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e he => ?_) (by positivity)
      obtain ⟨h1,h2⟩ := crossing_ends he
      exact mul_le_mul_of_nonneg_left (add_le_add (hD _ h1) (hD _ h2))
        (add_nonneg (h.nonneg _) (h.nonneg _))
    _ = _ := by
      rw [← Finset.sum_mul,ratio,mass]
      field_simp
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Cut
end
