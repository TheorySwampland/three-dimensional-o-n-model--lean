module

public import ONModel3D.StatisticalMechanics.Susceptibility.Ray.Definition
public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Coupling
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Curve
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Upper

/-! In two dimensions the conditional angular radii are identically one.
Consequently the comparison of imaginary-angle ratios applies directly to
the spherical partition function, with all field legs allowed to vary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray

open PhaseDiagram LeeYang
open FixedCenter.Large.Plane (radius radius_nonneg radius_sq charge coupling tablePartition localRatio)
open Stiffness.Spectator (spun spun_eq_mean)
open Stiffness.Slab (act continuous_act table_ratio_mono)

theorem axes : (0 : Fin (2 : ℕ+)) ≠ 1 := by decide

theorem radius_eq_one (s : Spin 2) : radius 0 1 s = 1 := by
  have hn := EuclideanSpace.norm_sq_eq s.val
  rw [norm_eq_of_mem_sphere] at hn
  change (1 : ℝ) ^ 2 = ∑ i : Fin 2, ‖s.val i‖ ^ 2 at hn
  rw [Fin.sum_univ_two] at hn
  rw [← sq_eq_sq₀ (radius_nonneg _) zero_le_one, radius_sq axes]
  simp only [Real.norm_eq_abs, sq_abs] at hn
  exact hn.symm

variable {V E : Type} [Fintype V] [Fintype E] (u v : E → V) {J A : E → ℝ} {w w' : V → ℝ}

def tilt (J : E → ℝ) (w : V → ℝ) (a : E → ℝ) : ℝ :=
  (tablePartition (charge u v) (Sum.elim J w) (Sum.elim a 0)).re /
    XY.partition (charge u v) (Sum.elim J w) 1

theorem ratio_eq (J : E → ℝ) (w : V → ℝ) (a : E → ℝ) :
    localRatio (N := 2) 0 1 u v J w a = fun _ => tilt u v J w a := by
  funext σ
  have h : coupling 0 1 u v J w σ = Sum.elim J w := by
    funext l
    cases l <;> simp [coupling, radius_eq_one]
  rw [localRatio, h, tilt]

theorem energy_eq (J : E → ℝ) (w : V → ℝ) :
    FixedCenter.Large.Plane.energy (N := 2) 0 u v J w 0 = act 0 u v J w := by
  funext σ
  simp [FixedCenter.Large.Plane.energy, act]

theorem spun_eq (hJ : ∀ e, 0 ≤ J e) (hw : ∀ x, 0 ≤ w x) (a : E → ℝ) :
    spun (N := 2) 0 1 u v J (act 0 u v J w) a =
      LeeYang.partition (act (N := 2) 0 u v J w) * tilt u v J w a := by
  have h := spun_eq_mean (u := u) (v := v) (U := 0) axes hJ hw (fun _ _ => rfl)
    continuous_const a
  rw [energy_eq, ratio_eq, LayerBridge.Capacity.mean_const (continuous_act _ _ _ _ _), mul_comm] at h
  exact h

theorem tilt_mono (hJ : ∀ e, 0 ≤ J e) (hA : ∀ e, J e ≤ A e)
    (hw : ∀ x, 0 ≤ w x) (hw' : ∀ x, w x ≤ w' x) (a : E → ℝ) :
    tilt u v J w a ≤ tilt u v A w' a := by
  apply table_ratio_mono
  · rintro (e | x)
    · exact hJ e
    · exact hw x
  · rintro (e | x)
    · exact hA e
    · exact hw' x

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Ray
end
