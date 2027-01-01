module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Central.Well
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Tube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A slowly varying optical source stays above a common positive floor inside
the whole screening annulus, including zero curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Strong (Placement)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {z : Peak.Sample} {r : Rates} {m : ℕ}
    {F : Frame} {w : Window} {B C R A b σ v K M : ℝ} {f : Point 2 → ℝ}

open Equator.Quiet.Profile (gain amp_ratio amp_pos)
open Equator.Quiet.Profile.Insertion (cut_one)
open Source.Motion (D Q Q_nonneg D_pos quadratic_norm)

theorem length_bound (hv : v ∈ Icc (0:ℝ) 1) (hs : 0 ≤ σ) (y : Point 2) :
    Single.length v σ 0 y ∈ Icc 0 (v+σ*‖y‖^2) := by
  let x := exp (-v) • y
  have he : ‖x‖ ≤ ‖y‖ := by
    rw [show x = exp (-v) • y from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr hv.1))
  have h₀ : 1 ≤ D σ x := le_add_of_nonneg_right (Q_nonneg hs x)
  rw [Single.length,add_zero]
  refine ⟨add_nonneg hv.1 (log_nonneg h₀),add_le_add le_rfl ?_⟩
  refine (log_le_sub_one_of_pos (D_pos hs x)).trans ?_
  rw [D,add_sub_cancel_left,Q]
  exact mul_le_mul_of_nonneg_left ((quadratic_norm x).trans
    (pow_le_pow_left₀ (norm_nonneg _) he 2)) hs

def Floor (ν : Construction.Mesh.Grid.Law) (b : ℝ) :=
  ∀ {F : Frame}, F.ν = ν → ∀ {w : Window} {R A v σ : ℝ}, 1 ≤ R → 1 ≤ A →
    12*R*A ≤ w.f → v ∈ Icc (0:ℝ) 1 → 0 ≤ σ → σ*(R*A)^2 ≤ 1 →
    ∀ y, ‖y‖ ≤ 6*R*A → b ≤ Single.field F w v σ 0 y

theorem floor (hν : IsFreeBoundaryState betaChi ν) :
    ∃ b > (0:ℝ), Floor ν b := by
  obtain ⟨C,hC,h⟩ := amp_ratio hν
  have hc := zero_lt_one.trans_le hC
  refine ⟨(exp 37 ^ 3)⁻¹ * C⁻¹,by positivity,?_⟩
  intro F hF w R A v σ hR hA hw hv hs hσ y hy
  have hp := one_le_mul_of_one_le_of_one_le hR hA
  have hl := length_bound hv hs y
  have he : Single.length v σ 0 y ≤ 37 := by
    have hi := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy 2) hs
    linarith only [hv.2,hi,hσ,hl.2]
  have h₁ : 0 < w.f := by linarith only [hp,hw]
  have h₂ : ‖y‖ ≤ w.f := by linarith only [hp,hw,hy]
  rw [Single.field,Frame.source,Single.window,add_zero,cut_one h₁ h₂,one_mul,gain,log_exp,hF]
  exact mul_le_mul (inv_anti₀ (by positivity)
    (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr he) 3))
    (h _ _ hl.1).1 (inv_pos.mpr hc).le (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay.Central
end
