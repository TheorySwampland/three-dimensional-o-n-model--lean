module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Read

/-! The value of every measured word is computed on the same
stationary quotient. At the empty word the equation follows from
the differentiated step and its normalization on the velocity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark

open Terminal Measured MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Separated (along speed)

variable {ι : Type} {R : Type*} (D : R → ι → R) (o : R → ℝ) (L : ι → ι → R)
    {F : ι → MvPowerSeries ι ℝ} {n M : ℕ}
    (p : R → Separated.Quotient F M)

theorem seed (hz : ∀ i, constantCoeff (F i) = 0)
    (hs : ∀ x, Separated.residue hz (p x) = o x) (z) :
    (Separated.residue hz (readout D L p z) : ℂ) = (observe D o L).seed z := by
  rcases z with ⟨i,_ | ⟨j,w⟩⟩
  · rw [readout,map_zero,Complex.ofReal_zero]
    rfl
  rw [readout,hs]
  rfl

private theorem append (i j : ι) (w : List ι) (k : ι) :
    readout D L p ((observe D o L).shift (i,j :: w) k) =
      p (D (w.foldl D (L i j)) k) := by
  simp only [observe,Canonical.register,List.cons_append,readout,List.foldl_append,
    List.foldl_cons,List.foldl_nil]

variable [Fintype ι] [DecidableEq ι]
    {K U : Matrix ι ι (Separated.Quotient F M)}

theorem response (hz : ∀ i, constantCoeff (F i) = 0)
    (ht : K * Separated.differential F M = U * K)
    (hu : ∀ i j, U i j = p (L i j))
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (hv : ((along hn ψ).mapMatrix K).mulVec (speed ψ) = speed ψ)
    (hD : ∀ x, euler n (along hn ψ (p x)) =
      ∑ i, along hn ψ (p (D x i)) * speed ψ i) :
    let y := fun z => along hn ψ (readout D L p z)
    ∀ z, euler n (y z) = ∑ i, y ((observe D o L).shift z i) * speed ψ i := by
  intro y
  rintro ⟨i,_ | ⟨j,w⟩⟩
  · have h0 := congrFun (Separated.root_motion hz ht hv) i
    change euler n (along hn ψ 0) = ∑ k, along hn ψ (p (L i k)) * speed ψ k
    rw [map_zero,show euler n 0 = 0 from map_zero (Scalar.E n)]
    change (∑ k, along hn ψ (U i k) * speed ψ k) = 0 at h0
    simp only [hu] at h0
    exact h0.symm
  · refine (hD (w.foldl D (L i j))).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (fun x => along hn ψ x * speed ψ k) (append D o L p i j w k).symm

theorem sense (hz : ∀ i, constantCoeff (F i) = 0)
    (ht : K * Separated.differential F M = U * K)
    (hu : ∀ i j, U i j = p (L i j))
    (hn : n ≤ M) (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)
    (hv : ((along hn ψ).mapMatrix K).mulVec (speed ψ) = speed ψ)
    (hD : ∀ x, euler n (along hn ψ (p x)) =
      ∑ i, along hn ψ (p (D x i)) * speed ψ i) :
    let y := fun z => (Separated.evaluate hn ψ (readout D L p z)).val
    let c := Period.project (Separated.evaluate hn ψ) (fun i j => K j i)
    let v := fun i => euler n (position ψ i)
    (∀ z, euler n (y z) = ∑ i, y ((observe D o L).shift z i) * v i) ∧
    (∀ j, ∑ i, Axis.derivative ψ j i • c i = generator (observe D o L) y (c j)) ∧
    columns c v = v := by
  have hroot (i j : ι) : U i j =
      readout D L p ((observe D o L).shift ((observe D o L).row i) j) :=
    (hu i j).trans (first D o L p i j).symm
  exact ⟨response D o L p hz ht hu hn ψ hv hD,Separated.transport_action ht hroot hn ψ,
    (Separated.mark_action hn ψ _).trans hv⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Mark
end
