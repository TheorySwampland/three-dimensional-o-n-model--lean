module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! # External magnetic coordinates and the compact unit shells -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

variable {m k : ℕ} {y : Config 2 m} {ρ : ℝ}

def Exterior (ρ : ℝ) (y : Config 2 m) : Prop :=
  Function.Injective (withCenter y) ∧ ∀ j, ρ/2 < radius (y j)

theorem Exterior.shrink (hy : Exterior ρ y) (hρ : 0 < ρ) : Exterior (ρ/4) y :=
  ⟨hy.1,fun j => lt_trans (by linarith : ρ / 4 / 2 < ρ / 2) (hy.2 j)⟩

theorem Exterior.neighborhood (hy : Exterior ρ y) :
    ∀ᶠ z in 𝓝 y, Exterior ρ z := by
  obtain ⟨J,hJ⟩ := (eventually_band (tendsto_id : Tendsto id (𝓝 y) (𝓝 y)) hy.1).exists
  have hr : ∀ᶠ z in 𝓝 y, ∀ j, ρ/2 < radius (z j) :=
    eventually_all.mpr fun j =>
      ((Geometry.continuous_radius.comp (continuous_apply j)).tendsto y).eventually_const_lt
        (hy.2 j)
  filter_upwards [hJ,hr] with z hz h
  exact ⟨band_distinct hz,h⟩

theorem exterior_eventually (hy : Function.Injective (withCenter y)) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, Exterior ρ y := by
  have hh : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ j, ρ/2 < radius (y j) := by
    refine eventually_all.mpr fun j => ?_
    have hn : y j ≠ 0 := fun h => (Fin.cons_injective_iff.mp hy).1 ⟨j,h⟩
    have ht : Tendsto (fun ρ : ℝ => ρ/2) (𝓝[>] 0) (𝓝 (0/2)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).div_const _
    exact ht.eventually_lt_const (by simpa using Geometry.radius_pos hn)
  exact hh.mono fun _ h => ⟨hy,h⟩

theorem plane_exterior (hρ : 0 < ρ) (a : Sphere.PlaneWord ρ) : Exterior ρ a.point := by
  have hh (j) : ρ/2 < radius (a.point j) := by
    refine (a.above j).trans_le ?_
    exact (le_abs_self _).trans ((norm_le_pi_norm (a.point j) 0).trans
      (Scaling.Collision.norm_le_radius _))
  refine ⟨Fin.cons_injective_iff.mpr ⟨?_,a.distinct⟩,hh⟩
  rintro ⟨j,hj⟩
  have he := a.above j
  rw [hj, Pi.zero_apply] at he
  linarith

/-- Each stress location is parameterized by its own unit annulus. -/
def shell (k : ℕ) : Set (Config 2 k) := {u | ∀ j, radius (u j) ∈ Set.Icc 1 2}

theorem compact_shell (k : ℕ) : IsCompact (shell k) := by
  refine (isCompact_closedBall 0 2).of_isClosed_subset ?_ ?_
  · unfold shell
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_Icc.preimage
      (Geometry.continuous_radius.comp (continuous_apply j))
  · intro u hu
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_two).mpr fun j =>
      (Scaling.Collision.norm_le_radius _).trans (hu j).2

theorem shell_zero : shell 0 = Set.univ := by
  ext u
  simp [shell]

theorem mass_zero : (volume : Measure (Config 2 0)).real (shell 0) = 1 := by
  have he : (Set.univ : Set (Config 2 0)) =
      Set.univ.pi (fun _ : Fin 0 => (Set.univ : Set (Point 2))) := by ext; simp
  rw [shell_zero, Measure.real_def, he]
  simp only [volume_pi_pi, Fin.prod_univ_zero, ENNReal.toReal_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
