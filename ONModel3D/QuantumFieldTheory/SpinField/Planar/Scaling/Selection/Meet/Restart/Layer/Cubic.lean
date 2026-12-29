module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Cubic.Moment
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface

/-! The compressed prediction intertwines every iterate. It
keeps every invariant reading that annihilates constants and sends
translation differences back into their original span. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer

namespace Cubic

open Reference Reading Reading.Orbit MeasureTheory Finset Filter LocalTest
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A Γ : Type} [Group Γ] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} (U : Cubic Γ K q)
    [Nonempty A] (hk : K.push q = q)
open Reading.Orbit renaming weight → stageWeight
variable [Fintype Γ] {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem reynolds_flux (hh : Homogeneous q) {x : regular hk} (hx : x ∈ flux hk hh) :
    U.reynolds hk x ∈ flux hk hh := by
  rw [U.reynolds_apply]
  exact (flux hk hh).smul_mem _ ((flux hk hh).sum_mem fun g _ => U.onTest_flux hk g hh hx)

theorem read_reynolds (J : regular hk →ₗ[ℝ] V)
    (hJ : ∀ g x, J (U.onTest hk g x) = J x) (x : regular hk) :
    J (U.reynolds hk x) = J x := by
  rw [U.reynolds_apply,map_smul,map_sum]
  simp_rw [hJ]
  exact invariant_sum _

variable {hk} (e : Estimates hk)

theorem project_flux (hh : Homogeneous q) {x : regular hk} (hx : x ∈ flux hk hh) :
    U.I hk (U.C e x) ∈ flux hk hh := by
  have he : average hk x = 0 := flux_average hk hh hx
  rw [U.project,he,zero_smul,sub_zero]
  exact U.reynolds_flux hk hh hx

theorem read_C (J : regular hk →ₗ[ℝ] V) (h₀ : J (unitTest e) = 0)
    (hJ : ∀ g x, J (U.onTest hk g x) = J x) (x : regular hk) :
    J (U.I hk (U.C e x)) = J x := by
  rw [U.project,map_sub,U.read_reynolds hk J hJ,map_smul,h₀,smul_zero,sub_zero]

theorem read_reduced (hh : Homogeneous q) (J : regular hk →ₗ[ℝ] V)
    (x : U.Sym hk) :
    (J.comp (U.I hk)) (U.reduced hh e x) = J (advance hh e (U.I hk x)) := by
  rw [LinearMap.comp_apply,U.reduced_apply]

theorem read_reduced_power (hh : Homogeneous q) (J : regular hk →ₗ[ℝ] V)
    (n : ℕ) (x : U.Sym hk) :
    (J.comp (U.I hk)) ((U.reduced hh e ^ n) x) = J ((advance hh e ^ n) (U.I hk x)) := by
  rw [LinearMap.comp_apply,U.reduced_power]

theorem reynolds_advance (hh : Homogeneous q) (x : regular hk) :
    U.reynolds hk (advance hh e x) = advance hh e (U.reynolds hk x) := by
  simp only [U.reynolds_apply,map_smul,map_sum,U.onTest_advance]

theorem project_advance (hh : Homogeneous q) (x : regular hk) :
    U.C e (advance hh e x) = U.reduced hh e (U.C e x) := by
  apply U.injective hk
  rw [U.reduced_apply,U.project,U.project,U.reynolds_advance,advance_mean,
    map_sub,map_smul,advance_unit,StatisticalMechanics.PhaseDiagram.Pressure.box_card,
    ← Nat.cast_smul_eq_nsmul ℝ,Nat.cast_pow,smul_smul,mul_comm (average hk x)]
  rfl

theorem project_power (hh : Homogeneous q) (n : ℕ) (x : regular hk) :
    U.C e ((advance hh e ^ n) x) = (U.reduced hh e ^ n) (U.C e x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ',pow_succ',mul_apply_eq_comp,mul_apply_eq_comp,
      U.project_advance,ih]

end Cubic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer
end
