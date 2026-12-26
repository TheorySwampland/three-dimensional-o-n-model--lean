module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Weight
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Closed

/-! Iterated Hilbert columns are represented by the continuous powers of
the real transfer kernel. Their inner product therefore has no complex phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

open FixedCenter.Large

def realKernel (N L : ℕ+) (β : ℝ) : C(Layer N L × Layer N L,ℝ) :=
  ⟨fun p => kernel β p.1 p.2, Vacuum.continuous_kernel β⟩

def realPower (N L : ℕ+) (β : ℝ) (m : ℕ) :=
  Large.Cylinder.power (law N L) (realKernel N L β) (m-1)

theorem power_real (β : ℝ) (m : ℕ) (p : Layer N L × Layer N L) :
    power N L β m p = (realPower N L β m p : ℂ) :=
  Large.Cylinder.power_ofReal (ρ := law N L) (K := realKernel N L β)
    (L := K N L β) (fun _ => rfl) (m-1) p

theorem power_symm (β : ℝ) (m : ℕ) (s t : Layer N L) :
    power N L β m (s,t) = power N L β m (t,s) := by
  have hK : Large.Cylinder.Hermitian (K N L β) := Vacuum.hermitian N L β
  have he := Large.Cylinder.Hermitian.comp_power (ρ := law N L) hK (m-1) t s
  change power N L β m (s,t) = conj (power N L β m (t,s)) at he
  rw [power_real β m (t,s), Complex.conj_ofReal] at he
  exact he.trans (power_real _ _ _).symm

theorem strip_power (β : ℝ) (n : ℕ) (s : Layer N L) :
    strip N L β n s = lift (Charge.column (Large.Cylinder.power (law N L) (K N L β) n) s) := by
  induction n with
  | zero =>
    rw [strip_zero]
    rfl
  | succ n ih =>
    rw [strip_succ,ih,Vacuum.T_lift]
    rfl

theorem product (β : ℝ) (m : ℕ) (s v : Layer N L) :
    ⟪strip N L β (m-1) v, strip N L β (m-1) s⟫_ℂ =
      ∫ y, power N L β m (y,s) * power N L β m (y,v) ∂law N L := by
  rw [strip_power,strip_power,Vacuum.inner_lift,Charge.dot]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change conj (power N L β m (y,v)) * power N L β m (y,s) =
    power N L β m (y,s) * power N L β m (y,v)
  rw [power_real β m (y,v),Complex.conj_ofReal,mul_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
