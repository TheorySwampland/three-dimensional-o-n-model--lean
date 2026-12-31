module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Bundle

/-! The weak equations on individual template columns are the matrix resolvent equations. A transfer with identity residue has an inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open Network.Flow.Mark (Chain)
open scoped Classical

variable {ι σ τ κ J X : Type} [CommRing J] [Algebra ℝ J] [Fintype τ] [DecidableEq τ]
    {A : Matrix τ τ J} {ρ : J →ₐ[ℝ] ℝ} {m : ℕ}

theorem invert (hρ : (RingHom.ker ρ.toRingHom)^m = ⊥) (hA : A.map ρ = 1) :
    ∃ T : Matrix τ τ J, A * T = 1 := by
  change ρ.toRingHom.mapMatrix A = 1 at hA
  have hn : IsNilpotent (A-1) := ⟨m,nil_matrix hρ (by rw [map_sub,hA,map_one,sub_self])⟩
  have hu := hn.isUnit_one_add
  rw [add_sub_cancel] at hu
  exact ⟨↑(hu.unit⁻¹),hu.unit.val_inv⟩

variable [Fintype ι] [Fintype κ] [AddCommGroup X] [Module J X]
    (a : Chain κ J X) (S : Matrix κ ι J) (P : Matrix ι κ J)
    (U : Matrix ι τ J) (O : X →ₗ[J] σ → J)

omit [Algebra ℝ J] [Fintype κ] in
theorem step_matrix (n : ℕ) (i : σ) (j : τ) :
    (step a O S n * U * A^(n+1)) i j =
      O (a.marked n (a.F (a.D (S *ᵥ U *ᵥ A^(n+1) *ᵥ Pi.single j 1)))) i := by
  rw [← step_apply,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one]
  rfl

theorem resolve (h : ∀ i j (μ : Dual ℝ J), HasSum
    (fun n : ℕ => μ ((P *ᵥ a.step n (a.D (S *ᵥ U *ᵥ A^(n+1) *ᵥ Pi.single j 1))) i))
    (μ (U i j))) : Resolves (step a (row a P) S) U A U := by
  intro i j μ
  simp only [step_matrix]
  exact h i j μ

def probe (O : X →ₗ[J] J) : X →ₗ[J] Unit → J := LinearMap.pi fun _ => O

def probeMatrix (y : τ → J) : Matrix Unit τ J := Matrix.of fun _ => y

omit [Fintype κ] in
theorem resolve_external {O : X →ₗ[J] J} {y : τ → J} (h : ∀ j (μ : Dual ℝ J), HasSum
    (fun n : ℕ => μ (a.edge O n (a.D (S *ᵥ U *ᵥ A^(n+1) *ᵥ Pi.single j 1))))
    (μ (y j))) : Resolves (step a (probe O) S) U A (probeMatrix y) := by
  intro i j μ
  simp only [step_matrix]
  exact h j μ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
