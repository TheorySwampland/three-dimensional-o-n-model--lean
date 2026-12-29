module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Synchronize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! # Strong local realization from a single compression of each exterior test

Only the prescribed finite list and its image under the inverse
unitary are needed, even when the ambient space is nonseparable. -/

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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V : H →ₗᵢ[ℂ] Ultra.Space U (fun i => Wave.Space (I i) (K i)))
  {A : VonNeumannAlgebra H}

theorem unitary_action {n : ι → ℕ} (hn : Tendsto n U atTop)
    (h : ∀ (Z : ∀ i, Matrix (K i) (K i) ℂ) (hz : ∀ i, ‖Z i‖ ≤ 1),
      pullback V (operator U (columnSeq I Z hz)) ∈ A.commutant)
    {a : H →L[ℂ] H} (ha : a ∈ A) (hu : a ∈ unitary (H →L[ℂ] H)) (s : Finset H) :
    Acts U V a s := by
  classical
  let u (j : s × Bool) : H := if j.2 then star a j.1.val else j.1.val
  obtain ⟨X,hX,hf⟩ := synchronize U hn (fun j => V (u j)) (fun j => V (a (u j)))
    (fun j k Z hz => exterior_invariant V (h Z hz) ha hu (u j) (u k))
  refine ⟨X,1,hX,fun x hx => ⟨(hf (⟨x,hx⟩,false)).1,?_⟩⟩
  have he : a (star a x) = x :=
    congrArg (fun L : H →L[ℂ] H => L x) (Unitary.mem_iff.mp hu).2
  have hb := (hf (⟨x,hx⟩,true)).2
  change star (operator U (rowSeq K X hX)) (V (a (star a x))) = V (star a x) at hb
  rwa [he] at hb

theorem of_exterior {n : ι → ℕ} (hn : Tendsto n U atTop)
    (h : ∀ Y : operators (fun i => Wave.Space (I i) (K i)),
      (∀ᶠ i in U, ∀ X : Matrix (I i) (I i) ℂ, Commute (Y.val i) (Wave.rows (K i) X)) →
        pullback V (operator U Y) ∈ A.commutant)
    (s : Finset H) : ∀ a ∈ A, Acts U V a s :=
  acts_of_unitary U V s fun _ ha hu =>
    unitary_action U V hn (fun Z hz => h (columnSeq I Z hz)
      (.of_forall fun i X => columns_commute (Z i) X)) ha hu s

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Recover
end
