module

public import ONModel3D.StatisticalMechanics.ExternalField.Model
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.PowerBound
import Mathlib.Data.ZMod.Basic

/-! The power bounds for a family that contains every cluster point of the
periodic states and is covariant under internal rotations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField

open Filter MeasureTheory PhaseDiagram
open FixedCenter.Large (Covering)
open QuantumFieldTheory.SpinField.Critical.Activation (fieldState)
open scoped InnerProductSpace Topology

variable {N : ℕ+}

/-- The cubic periods `n!` are eventually divisible by every integer. -/
def factorialCovering : Covering :=
  letI (n : ℕ) : NeZero n.factorial := ⟨n.factorial_ne_zero⟩
  { Cell := fun n => Fin 3 → ZMod n.factorial
    group := fun _ => inferInstance
    finite := fun _ => inferInstance
    map := fun n => (Int.castAddHom (ZMod n.factorial)).compLeft (Fin 3)
    surjective := fun n y => by
      choose x hx using fun k => ZMod.intCast_surjective (y k)
      exact ⟨x, funext hx⟩
    fine := fun q hq => by
      filter_upwards [eventually_ge_atTop q] with n hn x hx k
      have h : ((x k : ℤ) : ZMod n.factorial) = 0 := congrFun hx k
      exact (Int.natCast_dvd_natCast.mpr (Nat.dvd_factorial hq hn)).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h) }

/-- Some rotation takes a coordinate direction to any unit spin. -/
theorem exists_rotate_unit (i : Fin N) (e : Spin N) :
    ∃ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotatePoint U (unit i) = e := by
  refine ⟨(ℝ ∙ ((unit i).val - e.val))ᗮ.reflection, Subtype.ext ?_⟩
  exact Submodule.reflection_sub
    ((norm_eq_of_mem_sphere (unit i)).trans (norm_eq_of_mem_sphere e).symm)

theorem powerBounds (hN : 2 ≤ N.val) {ν : StateFamily N}
    (hcluster : ∀ β : ℝ, 0 < β → ∀ (e : Fin N) (h : ℝ), 0 < h → ∀ c : Covering,
      ∀ μ : ProbabilityMeasure (SpinConfiguration N),
        MapClusterPt μ atTop (fun n => fieldState β (c.map n) e h) → μ = ν β (unit e) h)
    (hrot : ∀ β : ℝ, 0 < β → ∀ (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (e : Spin N) (h : ℝ),
      0 < h → ν β (rotatePoint U e) h = rotateLaw U (ν β e h)) :
    HasPowerBounds ν (1/125) (3/314) := by
  intro K hK hp
  obtain ⟨C, hC, hf⟩ := FixedCenter.Large.exists_cluster_bound hN hK hp
  obtain ⟨D, _, ht⟩ := FixedCenter.Large.exists_temperature_bound hN hK hp
  refine ⟨max C D, lt_max_of_lt_left hC, fun β hβ hm => ⟨fun e h hh => ?_, fun β' hβ' => ?_⟩⟩
  · let i : Fin N := ⟨0, N.pos⟩
    obtain ⟨μ, hμ⟩ := exists_clusterPt_of_compactSpace
      (map (fun n => fieldState β (factorialCovering.map n) i h) atTop)
    have he := hcluster β (hp hβ) i h hh.1 factorialCovering μ hμ
    have hb := hf β hβ hm factorialCovering i h hh.1 hh.2 μ hμ
    obtain ⟨U, rfl⟩ := exists_rotate_unit i e
    have hi : ⟪(rotatePoint U (unit i)).val, magnetization (ν β (rotatePoint U (unit i)) h)⟫_ℝ =
        magnetization μ i := by
      rw [hrot β (hp hβ) U _ h hh.1, ← he, magnetization_rotate]
      refine (U.inner_map_map _ _).trans ?_
      simp [unit, EuclideanSpace.inner_single_left]
    rw [hi]
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg hh.1.le _))
  · exact (ht β hβ β' hβ' hm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (abs_nonneg _) _))

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField
end
