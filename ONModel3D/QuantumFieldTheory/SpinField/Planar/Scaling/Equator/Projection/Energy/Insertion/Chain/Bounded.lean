module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Chain.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.TimeGrowth

/-! The same time gap separates the reflected word after any
number of insertions. A pointwise Wick estimate therefore suffices
for an operator bound independent of the initial word length. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion

open Critical Critical.Rotation QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open scoped InnerProductSpace

variable {M : MomentFamily 2} {K : Rotation.Kernel 2}
    {h : Reflected M (coordinateFieldMirror 0)} {t R : ℝ}

theorem operators (V : PointFamily h K) (hd : ChartDensity M K)
    (ht : 0 < t) (hR : 0 < R)
    (hb : ∀ (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n),
      (∀ a b, a ≠ b → t ≤ |x a 0 - x b 0|) → |K n l x| ≤ R^n) :
    ∃ A : Fin 2 → h.gram.Space →L[ℂ] h.gram.Space, (∀ j, ‖A j‖ ≤ R) ∧
      ∀ (j : Fin 2) (n : ℕ) (l : Fin n → Fin 2) (x : Config 2 n), Spaced 0 t x →
        A j (V.vector n l x) = V.vector (n+1) (Fin.cons j l) (prepend 0 t x) := by
  let U := {u : Start 2 0 // Spaced 0 t u.positions}
  have he (j : Fin 2) : ∃ A : h.gram.Space →L[ℂ] h.gram.Space, ‖A‖ ≤ R ∧
      ∀ u : U, A (V.chain j t u.val 0) = V.chain j t u.val 1 := by
    refine insertion (v := fun n (u : U) => V.chain j t u.val n) hR
      (fun n i k => V.chain_symmetric hd j ht i.val k.val n (n+1)) ?_
    rintro ⟨u,hu⟩
    refine ⟨R^u.length,fun n => ?_⟩
    have hp := u.positive.chain ht n
    have hs := (hu.chain ht n).reflected
    have hg := V.gram (chainLabels (N := 2) j n u.labels) (chainLabels (N := 2) j n u.labels) hp hp
    have hv := (inner_self_eq_norm_sq (𝕜 := ℂ) (V.chain j t u n)).symm.trans
      (congrArg Complex.re hg)
    rw [Complex.ofReal_re] at hv
    apply le_of_sq_le_sq _ (by positivity)
    rw [hv,mul_comm,← pow_add, sq, ← pow_add]
    exact (le_abs_self _).trans (hb _ _ _ hs)
  choose A ha he using he
  refine ⟨A,ha,?_⟩
  intro j n l x hx
  let u : Start 2 0 := ⟨n,l,x,hx.positive ht⟩
  exact (congrArg (A j) (V.chain_zero j t u)).symm.trans
    ((he j ⟨u,hx⟩).trans (V.chain_one j t u))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion
