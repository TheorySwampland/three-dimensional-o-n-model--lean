module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Operator

/-! # Simultaneous comparison against lattice-dependent exterior contractions -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover

open Matrix
open scoped Matrix.Norms.L2Operator
open Filter Ultra
open scoped Topology InnerProductSpace

variable {ι : Type*} {I K : ι → Type*}
  [∀ i, Fintype (I i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (K i)] (U : Ultrafilter ι)

def columnSeq (I : ι → Type*) [∀ i, Fintype (I i)]
    (Z : ∀ i, Matrix (K i) (K i) ℂ) (hz : ∀ i, ‖Z i‖ ≤ 1) :
    operators (fun i => Wave.Space (I i) (K i)) :=
  ⟨fun i => columns (I i) (Z i),1,fun i => columns_bound (hz i)⟩

variable {N : Type*} [Fintype N] [DecidableEq N]
    (x y : N → sections (fun i => Wave.Space (I i) (K i)))

omit [∀ i, DecidableEq (I i)] [DecidableEq N] in
theorem exterior_limit (Z : ∀ i, N → N → Matrix (K i) (K i) ℂ)
    (hz : ∀ i j k, ‖Z i j k‖ ≤ 1) :
    Tendsto (fun i => ∑ j, ∑ k, ⟪(x j).val i,columns (I i) (Z i j k) ((x k).val i)⟫_ℂ)
      U (𝓝 (∑ j, ∑ k, ⟪vector U (x j),
        operator U (columnSeq I (fun i => Z i j k) (fun i => hz i j k)) (vector U (x k))⟫_ℂ)) :=
  tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun k _ =>
    matrix_element U (columnSeq I (fun i => Z i j k) (fun i => hz i j k)) (x j) (x k)

omit [∀ i, DecidableEq (I i)] [DecidableEq N] in
theorem gap_limit (h : ∀ j k (Z : ∀ i, Matrix (K i) (K i) ℂ) (hz : ∀ i, ‖Z i‖ ≤ 1),
      ⟪vector U (x j),operator U (columnSeq I Z hz) (vector U (x k))⟫_ℂ =
      ⟪vector U (y j),operator U (columnSeq I Z hz) (vector U (y k))⟫_ℂ)
    (Z : ∀ i, N → N → Matrix (K i) (K i) ℂ) (hz : ∀ i j k, ‖Z i j k‖ ≤ 1) :
    Tendsto (fun i => ((∑ j, ∑ k, ⟪(x j).val i,columns (I i) (Z i j k) ((x k).val i)⟫_ℂ) -
      (∑ j, ∑ k, ⟪(y j).val i,columns (I i) (Z i j k) ((y k).val i)⟫_ℂ)).re) U (𝓝 0) := by
  have hx := exterior_limit U x Z hz
  have hy := exterior_limit U y Z hz
  simp only [h] at hx
  have ht := (Complex.continuous_re.tendsto _).comp (hx.sub hy)
  rw [sub_self,Complex.zero_re] at ht
  exact ht

omit [DecidableEq N] in
private theorem sum_limit (a b : ι → N → ℝ) (f : ι → ℝ)
    (hf : Tendsto f U (𝓝 0))
    (he : ∀ i, (∑ j, a i j ^ 2) + (∑ j, b i j ^ 2) ≤ f i) (j : N) :
    Tendsto (fun i => a i j ^ 2 + b i j ^ 2) U (𝓝 0) := by
  refine squeeze_zero (fun i => add_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun i => le_trans ?_ (he i)) hf
  exact add_le_add (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem fit (h : ∀ j k (Z : ∀ i, Matrix (K i) (K i) ℂ) (hz : ∀ i, ‖Z i‖ ≤ 1),
      ⟪vector U (x j),operator U (columnSeq I Z hz) (vector U (x k))⟫_ℂ =
      ⟪vector U (y j),operator U (columnSeq I Z hz) (vector U (y k))⟫_ℂ) :
    ∃ X : ∀ i, Matrix (I i) (I i) ℂ, (∀ i, ‖X i‖ ≤ 1) ∧
      ∀ j, Tendsto (fun i => ‖Wave.rows (K i) (X i) ((x j).val i) - (y j).val i‖ ^ 2 +
        ‖Wave.rows (K i) (X i)ᴴ ((y j).val i) - (x j).val i‖ ^ 2) U (𝓝 0) := by
  choose X Z hx hz he using fun i => common (N := N) (I := I i) (K := K i)
    (fun j => (x j).val i) (fun j => (y j).val i)
  exact ⟨X,hx,sum_limit U
    (fun i j => ‖Wave.rows (K i) (X i) ((x j).val i) - (y j).val i‖)
    (fun i j => ‖Wave.rows (K i) (X i)ᴴ ((y j).val i) - (x j).val i‖)
    _ (gap_limit U x y h Z hz) he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
