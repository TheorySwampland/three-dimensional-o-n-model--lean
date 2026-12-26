module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Merge.Cross

/-! Every separated cluster contributing to a cumulant has at least one active label at each sufficiently large layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

variable [Fintype ι] {U : Finset ι} {S : ℝ}

theorem gap_le (h : Levels P.M P.L P.J) (he : P.ε ≤ 1/2) (hl : l ∈ Icc 1 P.J) :
    P.gap l ≤ P.L := by
  have hm := zero_lt_one.trans h.base
  have ht := (one_le_div (by positivity : (0:ℝ) < P.M^l)).mpr (h.low_at (mem_Icc.mp hl).2)
  rw [Param.gap,Param.ratio,max_eq_right ht]
  exact h.upper hl (by decide) he

theorem Cross.active (h : Cross x P.L S U) (hp : P.Fits) (hl : Levels P.M P.L P.J)
    (hr : Reach (switched P W J x A) 0 P.J (initial (whole ι)) t s) (ht : t < P.J) :
    ∃ C ∈ s.blocks, ∃ i ∈ U, some i ∈ C := by
  let p (o : Option ι) := ∃ i ∈ U, o = some i
  have he (i) : p (some i) ↔ i ∈ U := by simp [p]
  have hm (l) (h₀ : l ≤ t+1) (i j) (h₁ : Near ((P.M:ℝ)^l) (x i) (x j)) :
      p (some i) ↔ p (some j) := by
    rw [he,he]
    exact h.same hp.L (hl.low_at (h₀.trans ht)) h₁
  obtain ⟨i,hi⟩ := h.within
  obtain ⟨j,hj⟩ := h.outside
  obtain ⟨C,hC,⟨o,ho,v,hv,rfl⟩,_⟩ := Count.Crosses.reach (p := p) hr hm
    ⟨_,mem_singleton_self _,⟨_,whole_mem i,(he i).mpr hi⟩,_,whole_mem j,mt (he j).mp hj⟩
  exact ⟨_,hC,v,hv,ho⟩

theorem Cross.renew (h : Cross x P.L S U) (hp : P.Fits) (hl : Levels P.M P.L P.J)
    (he : P.ε ≤ 1/2)
    (hr : Reach (switched P W J x A) 0 P.J (initial (whole ι)) t s) (ht : t < P.J)
    (hj : J < t+1) (hs : S ≤ (P.M:ℝ)^(t+1))
    (hc : ∀ C i j, ¬ Close (switched P W J x A) (t+1) s C i j) :
    ∃ i ∈ U, State.Free (switched P W J x A) (t+1) s i := by
  obtain ⟨C,hC,i,hi,hi'⟩ := h.active hp hl hr ht
  obtain ⟨n,hn,h₁⟩ := h.far
  refine ⟨i,hi,C,hC,hi',?_⟩
  simp only [switched,ite_eq_right (not_le.mpr hj)]
  refine ⟨n,hn,fun j hj' hjC => ?_,fun _ => Or.inl (by simp)⟩
  have hn' : j ∉ U := by
    intro hv
    rcases le_total (s.time i) (s.time j) with hi₀|hi₀
    · exact hc C i j ⟨hC,hi',hjC,hj'.symm,trivial,fun c => (h.diam i hi j hv c).trans hs,hi₀⟩
    exact hc C j i ⟨hC,hjC,hi',hj',trivial,fun c => (h.diam j hv i hi c).trans hs,hi₀⟩
  exact (gap_le hl he (mem_Icc.mpr ⟨by omega,ht⟩)).trans
    ((show P.L ≤ 6*P.L by linarith [hp.L]).trans (h₁ i hi j hn'))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
