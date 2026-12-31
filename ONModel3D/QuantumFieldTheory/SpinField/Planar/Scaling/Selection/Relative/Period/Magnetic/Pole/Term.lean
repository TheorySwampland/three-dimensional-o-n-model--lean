module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Progression

/-! A transfer with scalar residue has one rate on each arithmetic progression. Its nilpotent part is killed by finite differences of uniformly bounded order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Matrix Module
open scoped Classical

variable {E V : Type} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup V] [Module ℝ V] {p d : ℕ} {c : ℝ}

def shift (p : ℕ) (c : ℝ) (x : ℕ → E) (n : ℕ) := x (n+p) - c • x n

def Term (p d : ℕ) (c : ℝ) (x : ℕ → E) : Prop := (shift p c)^[d] x = 0

variable {x : ℕ → E}

theorem Term.map (h : Term p d c x) (f : E →ₗ[ℝ] V) : Term p d c (fun n => f (x n)) := by
  have he (k : ℕ) : (shift p c)^[k] (fun n => f (x n)) =
      fun n => f (((shift p c)^[k] x) n) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [Function.iterate_succ_apply',ih,shift,map_sub,map_smul]
      rfl
  unfold Term at *
  rw [he,h]
  exact funext fun n => map_zero f

theorem Term.polynomial (h : Term p d 1 x) : Polynomial p x := by
  have he : (shift p 1 : (ℕ → E) → ℕ → E) = delta p := by
    funext y n
    rw [shift,one_smul]
    rfl
  exact ⟨d,he ▸ h⟩

theorem Term.modes {S : Set ℝ} (h : Term p d c x) (hc : c ∈ S) (μ : Dual ℝ E) :
    Modes p S (fun n => μ (x n)) := by
  have hh := h.map μ
  generalize (fun n => μ (x n)) = y at *
  clear h
  induction d generalizing y with
  | zero =>
    change y = 0 at hh
    rw [hh]
    exact Modes.small tendsto_const_nhds
  | succ d ih =>
    apply Modes.lift hc
    exact ih (shift p c y) (by unfold Term at *; rwa [Function.iterate_succ_apply] at hh)

variable {J ι : Type} [CommRing J] [Algebra ℝ J] [Fintype ι] [DecidableEq ι]
    {ρ : J →ₐ[ℝ] ℝ} {A : Matrix ι ι J} {y : ℕ → ι → J}

theorem transfer_term (hρ : (RingHom.ker ρ.toRingHom)^d = ⊥)
    (hA : ρ.toRingHom.mapMatrix A = c • (1 : Matrix ι ι ℝ))
    (hy : ∀ n, y (n+p) = A *ᵥ y n) : Term p d c y := by
  let U := A - c • (1 : Matrix ι ι J)
  have hu : ρ.toRingHom.mapMatrix U = 0 := by
    have he : ρ.toRingHom.mapMatrix (c • (1 : Matrix ι ι J)) = c • (1 : Matrix ι ι ℝ) := by
      change Matrix.map _ ρ = _
      rw [Matrix.map_smul _ _ (map_smul ρ _)]
      exact congrArg (c • ·) (map_one ρ.toRingHom.mapMatrix)
    rw [show U = _ from (rfl : U = A - c • (1 : Matrix ι ι J)),map_sub,hA,he,sub_self]
  have he (k n : ℕ) : ((shift p c)^[k] y) n = (U^k) *ᵥ y n := by
    induction k generalizing n with
    | zero => rw [pow_zero,one_mulVec]; rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply',shift,ih,ih,hy,pow_succ,← Matrix.mulVec_mulVec]
      rw [show U *ᵥ y n = A *ᵥ y n - c • y n from by
        unfold U
        rw [Matrix.sub_mulVec,Matrix.smul_mulVec,one_mulVec]]
      rw [Matrix.mulVec_sub,Matrix.mulVec_smul]
  unfold Term
  funext n
  rw [he,nil_matrix hρ hu,zero_mulVec]
  rfl

theorem subsequence (hρ : (RingHom.ker ρ.toRingHom)^d = ⊥)
    (hA : ρ.toRingHom.mapMatrix A = c • (1 : Matrix ι ι ℝ))
    (hy : ∀ n, y (n+1) = A *ᵥ y n) (q : ℕ) :
    Term 1 d (c^q) (fun n => y (q*n)) := by
  have he (n k : ℕ) : y (n+k) = A^k *ᵥ y n := by
    induction k with
    | zero => rw [pow_zero,one_mulVec,add_zero]
    | succ k ih => rw [← add_assoc,hy,ih,pow_succ',Matrix.mulVec_mulVec]
  refine transfer_term (A := A^q) hρ ?_ (fun n => ?_)
  · rw [map_pow,hA,smul_pow,one_pow]
  rw [Nat.mul_succ,he (q*n) q]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
