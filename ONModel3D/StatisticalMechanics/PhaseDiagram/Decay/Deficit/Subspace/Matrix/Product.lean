module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Matrix.Gram

/-! Matching the bound for the acted two-column table with the actual conditional Gram matrix. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Table.Partition
open Table.Moment (Bounded)

variable {I V Ω : Type} [DecidableEq I] [Fintype I] [Fintype V] [MeasurableSpace Ω]
    {Q : V → Ω → ℝ} {E : (Ω → ℝ) → ℝ}

/-- Apply the same row operators to the two factors in a Gram matrix. -/
theorem pair_action (M : I → V → V → ℝ) (E₀ : (Ω → ℝ) → ℝ)
    (h : Expectation E) (hQ : ∀ v, Bounded (Q v)) (x y : I → V) :
    act (Sum.elim M M) (pairMean (fun _ => True) E₀ Q E) (Sum.elim x y) =
      E (fun σ => act M (fun z => Tensor.appell E₀ Q z σ) x *
        act M (fun z => Tensor.appell E₀ Q z σ) y) := by
  let W := (Equiv.sumArrowEquivProdArrow I I V).symm
  let a (z : (I → V) × (I → V)) :=
    (∏ i, M i (x i) (z.1 i)) * ∏ i, M i (y i) (z.2 i)
  let b (z : (I → V) × (I → V)) (σ : Ω) :=
    Tensor.appell E₀ Q z.1 σ * Tensor.appell E₀ Q z.2 σ
  have hb (z) : Bounded (b z) :=
    (appell_bounded E₀ hQ z.1).mul (appell_bounded E₀ hQ z.2)
  have he (σ) :
      act M (fun z => Tensor.appell E₀ Q z σ) x * act M (fun z => Tensor.appell E₀ Q z σ) y =
        ∑ z, a z * b z σ := by
    rw [act, act, sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by unfold a b; ring
  simp_rw [he]
  rw [h.sum_smul univ a b (fun z _ => hb z), act, ← W.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨u, v⟩ := z
  rw [Fintype.prod_sum_type, pairMean]
  simp only [a, b, Sum.elim_inl, Sum.elim_inr, W,
    Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr,
    ← appell_eq]

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {A ε b B c : ℝ} {R r k f : ℕ} {p : ℤ} {M : Mesh A R r p ε}
    {T : Finset (Fin f)} {l : Fin f → Fin M.B}

namespace Mesh

variable (M : Mesh A R r p ε)

def embed (T : Finset (Fin f)) (l : Fin f → Fin M.B) (x : M.Position T l)
    (u : Fin f) : ↥M.box :=
  ⟨x.val u, M.region_range T l u (Fintype.mem_piFinset.mp x.property u)⟩

theorem embed_injective (T : Finset (Fin f)) (l : Fin f → Fin M.B) :
    Function.Injective (M.embed T l) :=
  fun _ _ h => Subtype.ext (funext fun u => congrArg Subtype.val (congrFun h u))

end Mesh

namespace Band

variable (D : Band M k b T l)

theorem table_action (x : M.Position T l) (σ : SpinConfiguration N) :
    act (fun u => matrix M.box (D.masked u))
      (fun z => Tensor.appell (state ν.toMeasure) (scaled i j ν R M.box) z σ) (M.embed T l x) =
        D.table i j ν x σ := by
  refine (rows_eq_act (S := M.box) (o := origin p) (d := D.d) (H := D.masked)
    (fun _ _ _ _ h => D.mask_support h) (fun z => appellAt i j ν R z σ) _).symm.trans ?_
  unfold table Mirror.Small.reading rows
  refine sum_congr rfl fun z _ => congrArg (· * _) (prod_congr rfl fun u _ => ?_)
  exact ite_eq_left (Fintype.mem_piFinset.mp x.property u)

/-- Operator bound for the matrix of conditional second moments on the
actual rectangular set of positions, at every conditional sample. -/
theorem table_bound (h : Control i j ν M k b c B) (hb : 1 ≤ b) (hc : 0 < c)
    (hr : 1+9*b ≤ r) (hf : f ≤ 2*r) (σ : SpinConfiguration N) :
    Bound (fun x y => ∫ τ, D.table i j ν x τ * D.table i j ν y τ ∂draw ν p σ)
      (D.major i j ν B c σ) := by
  let H (u : Fin f) := matrix M.box (D.masked u)
  have hz : (fun u : Twin f => matrix M.box (D.masked (label u))) = Sum.elim H H := by
    funext u
    cases u <;> rfl
  have ht := D.gram_bound h hb hc hr hf σ
  rw [hz] at ht
  have hi := M.embed_injective T l
  have hh := bound_restrict hi hi (ht.equiv leftPart rightPart)
  refine Eq.mp ?_ hh
  congr 1
  funext x y
  rw [bend_elim, pair_action (Q := scaled i j ν R M.box) H _ expectation_state
    (fun u : ↥M.box => signal_bound i j ν R u)]
  exact congrArg (state (draw ν p σ)) (funext fun τ =>
    congrArg₂ (· * ·) (D.table_action x τ) (D.table_action y τ))

end Band

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
