module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Read

/-! The two products in the placement discrepancy have the same modulus of continuity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Filter Stress MeasureTheory
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open Heated.Insertion (centered)
open Truncate (high_le_one)
open Heat (cosine)

variable {β M N A B D : ℝ} {r R : ℕ} {x y z u v : Site}
    {μ : Collision.State} {q : Charge Site} {j : Fin 3}

private theorem cross {a b c d P Q T U : ℝ} (ha : |a| ≤ P) (hd : |d| ≤ Q)
    (hc : |a-c| ≤ T) (hb : |b-d| ≤ U) :
    |a*b-c*d| ≤ P*U+T*Q := by
  rw [show a*b-c*d = a*(b-d)+(a-c)*d by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha))
    (mul_le_mul hc hd (abs_nonneg _) ((abs_nonneg _).trans hc))

theorem oscillation (hr : 0 < r)
    (he : Reader β R (fun X => ∫ σ, X σ ∂μ.toMeasure))
    (hl : Reader β R (outer μ q))
    (hp : Product β r x y z (fun X => ∫ σ, X σ ∂μ.toMeasure) M)
    (hq : Product β r x y z (outer μ q) (M*N))
    (hH : Price β r (centered μ j) D)
    (h₀ : ∀ i, Price β r (field 0 i) A)
    (hu : ∀ i, Price β r (field u i) A)
    (hv : ∀ i, Price β r (field v i) A)
    (h₁ : ∀ i, Price β r (field 0 i - field u i) B)
    (h₂ : ∀ i, Price β r (field 0 i - field v i) B) :
    |Mark.gap μ q z j (dipole x y) - Mark.gap μ q z j (dipole (x+u) (y+v))| ≤
      32*M^2*N*A^3*B*D := by
  have ho : Price β r (fun _ => 1) 1 :=
    ⟨continuous_const,fun _ _ _ => rfl,high_le_one (by decide) hr continuous_const (by simp)⟩
  have ha := cross (hp.bound he ho h₀ h₀) (hq.bound hl hH hu hv)
    (hp.change he ho h₀ hu h₁ h₂) (hq.change hl hH h₀ hu h₁ h₂)
  have hb := cross (hp.bound he hH h₀ h₀) (hq.bound hl ho hu hv)
    (hp.change he hH h₀ hu h₁ h₂) (hq.change hl ho h₀ hu h₁ h₂)
  simp only [read,add_zero,mul_one] at ha hb
  rw [Mark.gap,Mark.gap,sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add ha hb).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement
