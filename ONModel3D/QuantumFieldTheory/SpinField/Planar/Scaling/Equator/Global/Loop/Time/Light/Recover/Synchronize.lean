module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Representative

/-! # Recovering one bounded local sequence on a finite table -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator
open Filter Ultra
open scoped Topology InnerProductSpace

variable {ι : Type*}

private theorem matched_vector {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] (U : Ultrafilter ι) (x y : sections E)
    (S T : operators E)
    (h : Tendsto (fun i => ‖S.val i (x.val i) - y.val i‖ ^ 2 +
      ‖T.val i (y.val i) - x.val i‖ ^ 2) U (𝓝 0)) :
    operator U S (vector U x) = vector U y ∧ operator U T (vector U y) = vector U x := by
  have hn := ((norm_vector U (act S x-y)).pow 2).add ((norm_vector U (act T y-x)).pow 2)
  have he := tendsto_nhds_unique hn h
  rw [map_sub,map_sub,← operator_vector,← operator_vector] at he
  exact ⟨sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he).1)),
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp he).2))⟩

variable {I K : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (K i)] (U : Ultrafilter ι)
  {N : Type*} [Fintype N]

theorem synchronize {n : ι → ℕ} (hn : Tendsto n U atTop)
    (u v : N → Ultra.Space U (fun i => Wave.Space (I i) (K i)))
    (h : ∀ j k (Z : ∀ i, Matrix (K i) (K i) ℂ) (hz : ∀ i, ‖Z i‖ ≤ 1),
      ⟪u j,operator U (columnSeq I Z hz) (u k)⟫_ℂ =
      ⟪v j,operator U (columnSeq I Z hz) (v k)⟫_ℂ) :
    ∃ X : ∀ i, Matrix (I i) (I i) ℂ, ∃ hx : ∀ i, ‖X i‖ ≤ 1, ∀ j,
      operator U (rowSeq K X hx) (u j) = v j ∧
      star (operator U (rowSeq K X hx)) (v j) = u j := by
  classical
  choose x hx using fun j => vector_surjective U hn (u j)
  choose y hy using fun j => vector_surjective U hn (v j)
  have hm := fit U x y (fun j k Z hz => by rw [hx,hx,hy,hy,h j k Z hz])
  obtain ⟨X,hX,hfit⟩ := hm
  let S := rowSeq K X hX
  let T := rowSeq K (fun i => (X i)ᴴ) fun i => (l2_opNorm_conjTranspose _).trans_le (hX i)
  have he : operator U T = star (operator U S) :=
    operator_adjoint U (.of_forall fun i => (Wave.star_rows (K := K i) (X i)).symm)
  refine ⟨X,hX,fun j => ?_⟩
  have hr := matched_vector U (x j) (y j) S T (hfit j)
  rw [hx,hy,he] at hr
  exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
