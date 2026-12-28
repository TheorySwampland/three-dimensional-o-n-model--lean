module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Limit

/-! A scalar update of every fixed multilinear pattern passes to the exact limiting block channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word

open Filter Asymptotics Module Reference Meet MvPowerSeries
open UniqueCFT.Rigidity.Approx (taylor coeff_taylor letter counts)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : Type*} {l : Filter σ} {b : Basis ι ℝ X}
    {u : ℤ → Reference.Expansion σ A X}
    {p : ℤ → Letter.Pattern A → MvPowerSeries ι ℝ}

variable [Fintype A] {c : ℕ} {K : Channel c A}

/-- At each fixed order, the actual update may have an error vanishing along
the visits. The order of this limit is independent of the test support. -/
def Pushes (l : Filter σ) (K : Channel c A) (u : ℤ → Reference.Expansion σ A X) : Prop :=
  ∀ (j : ℤ) (S : Finset Site) (x : ↥S → A) (k : ℕ) (z : Fin k → X), Tendsto (fun n =>
    (u (j+1) S x n k z) -
      ∑ y, u j (K.support S) y n k z * (K.block S y).mass x) l (𝓝 0)

theorem Pushes.coefficient (h : Pushes l K u) (b : Basis ι ℝ X) (j : ℤ)
    (x : Letter.Pattern A) (d : ι →₀ ℕ) : Tendsto (fun s =>
      coeff d (series b u s (j+1) x) -
      ∑ y, coeff d (series b u s j ⟨K.support x.1,y⟩) * (K.block x.1 y).mass x.2) l (𝓝 0) := by
  let A := Finset.univ.filter (fun w : Fin d.degree → ι => counts w = d)
  have he := tendsto_finsetSum A fun w _ => h j x.1 x.2 d.degree
    (b.equivFunL.symm.toContinuousLinearMap ∘ letter w)
  simp only [Finset.sum_const_zero,Finset.sum_sub_distrib] at he
  refine he.congr fun n => ?_
  simp only [series,coeff_taylor _ (d := d) rfl,Finset.sum_mul]
  rw [Finset.sum_comm (s := A)]
  rfl

theorem Limits.update [l.NeBot] (h : Limits l b u p) (hk : Pushes l K u) (j : ℤ) :
    p (j+1) = Letter.update K _ (p j) := by
  funext x
  ext d
  rw [Letter.update_apply,map_sum]
  have hu := tendsto_finsetSum Finset.univ fun y _ =>
    (h j ⟨K.support x.1,y⟩ d).mul_const ((K.block x.1 y).mass x.2)
  have he := (hk.coefficient b j x d).add hu
  simp only [sub_add_cancel,zero_add] at he
  refine (tendsto_nhds_unique (h (j+1) x d) he).trans ?_
  exact Finset.sum_congr rfl fun _ _ => (coeff_mul_C _ _ _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word
end
