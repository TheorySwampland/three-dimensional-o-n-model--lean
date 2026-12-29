module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Modes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Power.Pair

/-! Heat mode bounds for two time slabs joined by identical gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time

open Matrix
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K] [DecidableEq J]

/-- The density on the ordered active words after summing the idle words. -/
def active (A : I × K → Matrix J J ℝ) (L g : ℕ) :
    Matrix ((Fin L → I) × (Fin L → I)) ((Fin L → I) × (Fin L → I)) ℝ :=
  density (slab A L) (interval A g)

theorem active_nonneg (A : I × K → Matrix J J ℝ) (L g : ℕ) : 0 ≤ active A L g :=
  density_nonneg _ _

theorem active_trace (A : I × K → Matrix J J ℝ) (L g : ℕ)
    (hT : (reflected A).IsHermitian) :
    (active A L g).trace = ((reflected A) ^ (2*L+2*g)).trace :=
  trace_eq _ _ hT (slab_reflected A L) (reflected_interval A g)

variable [DecidableEq I]

/-- Both gaps contribute one copy of the normalized heat spectrum. -/
theorem modes (A : I × K → Matrix J J ℝ) (L g : ℕ) {m : ℕ} {ρ z C r s ε : ℝ}
    (hT : (reflected A).PosSemidef) (hNorm : ‖reflected A‖ ≤ ρ)
    (hρ : 0 < ρ) (hz : 0 < z) (hs : 0 < s) (hm : (m : ℝ) ≤ g*s)
    (hb : ρ^(2*g)/z * ((reflected A) ^ (2*L)).trace ≤ Real.exp (C*r)^2)
    (ht : (((reflected A) ^ m).trace/ρ^m)^2 ≤ Real.exp (ε*r)) :
    Heat.Modes (z⁻¹ • active A L g) C r s ε := by
  classical
  let T := reflected A
  obtain ⟨d, hd⟩ := Board.real_spectrum hT
  have hv i : d.val i ≤ ρ := (hd i).trans hNorm
  obtain ⟨e, he⟩ := Board.tensor_resolution d d hρ hρ hv hv
  have hB := bound (slab A L) hT.isHermitian L (slab_gram A L)
  have hb' : (ρ*ρ)^g/z * (T^(2*L)).trace ≤ Real.exp (C*r)^2 := by
    rw [← pow_two ρ, ← pow_mul]
    exact hb
  have ht' : ((T ⊗ₖ T)^m).trace/(ρ*ρ)^m ≤ Real.exp (ε*r) := by
    rw [Board.relative_product, ← pow_two]
    exact ht
  rw [active, density_eq, reflected_interval, ← Board.tensor_power]
  exact Heat.of_board e (mul_pos hρ hρ) hz he hB hs hm hb' ht'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Time
end
