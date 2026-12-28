module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.System

/-!
# The kernel of a positive-height mirror

Analyticity and monotonicity propagate a single vanishing self-reading
to the whole positive axis. Detection then identifies the kernel with
the sources whose free predictions vanish at every positive scale.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a p u : ℝ}
    {c : Part} {n : ℕ → ℕ} {Z : Local c n} {m : ℕ} {Q : Tests}

namespace Tower

open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open Shell (mirror mirror_nonneg)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {U V : PointSource n}
    {X Y Z' : Observable} {s t : ℕ} {b : ℝ}

open Grading

namespace System

variable (P : System ν z n E) {x y : E}

theorem plane_nonneg (hu : 0 < u) (x : E) : 0 ≤ P.plane u x x := by
  refine ge_of_tendsto (P.plane_tendsto hu x x) ?_
  filter_upwards [(P.source x).support_fraction (half_pos hu)] with j hj
  rw [test, form_sq P.free ((P.source x).bounded j) ((P.source x).support j) hj]
  exact sq_nonneg _

theorem plane_anti (hu : 0 < u) (hub : u ≤ b) (x : E) : P.plane b x x ≤ P.plane u x x := by
  refine le_of_tendsto_of_tendsto (P.plane_tendsto (hu.trans_le hub) x x)
    (P.plane_tendsto hu x x) ?_
  filter_upwards [(P.source x).support_fraction (half_pos hu)] with j hj
  exact form_anti P.free ((P.source x).bounded j) ((P.source x).support j) hj
    (Nat.floor_mono (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hub two_pos.le)
      (Nat.cast_nonneg _)))

theorem propagate (hu : 0 < u) (he : P.plane u x x = 0) (hb : 0 < b) :
    P.plane b x x = 0 := by
  have h : (fun r => P.plane r x x) =ᶠ[𝓝 (u+1)] fun _ => 0 := by
    filter_upwards [lt_mem_nhds (lt_add_one u)] with t ht
    exact le_antisymm ((P.plane_anti hu ht.le x).trans_eq he)
      (P.plane_nonneg (hu.trans ht) x)
  exact (P.plane_analytic x x).eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioi (show u+1 ∈ Set.Ioi (0:ℝ) from by
      exact hu.trans (lt_add_one u)) h hb

theorem null_of_plane (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hu : 0 < u) (he : P.plane u x x = 0) : (P.source x).Null := by
  obtain ⟨_, hd⟩ := P.degree x
  refine hd.null_of_moving P.free ht hn fun r b hb hr => ?_
  have h := P.plane_tendsto hb x x
  rw [P.propagate hu he hb] at h
  have hsq : Tendsto (fun j => mirror ν ((P.source x).X j) (r j) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [(P.source x).support_fraction (half_pos hb),
      (PointSource.fraction_limit hn (half_pos hb)).eventually_lt hr (half_lt_self hb)]
      with j hj hle
    have hl : ⌊b / 2 * n j⌋₊ ≤ r j := by
      exact_mod_cast ((mul_lt_mul_iff_right₀ (mesh (n j)).property).mp hle).le
    rw [← form_sq P.free ((P.source x).bounded j) ((P.source x).support j) (hj.trans hl)]
    exact form_anti P.free ((P.source x).bounded j) ((P.source x).support j) hj hl
  simpa only [Real.sqrt_sq (mirror_nonneg ..), Real.sqrt_zero] using hsq.sqrt

theorem plane_of_null (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hu : 0 < u) (hx : (P.source x).Null) (y : E) : P.plane u x y = 0 := by
  have h := P.plane_mirror (half_pos hu) x y
  rw [show 2 * (u/2) = u by ring] at h
  obtain ⟨_, hd⟩ := P.degree y
  have hz : Tendsto (fun j => position (mesh (n j)) (0 : Site)) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (PointSource.image_limit hn (half_pos hu)) 0
  exact tendsto_nhds_unique h (mixed_zero P.free (wall_of_twist P.free ht) hn hz
    (twice_limit hn (half_pos hu)) (PointSource.image_ne (half_pos hu)).symm hx
    (reflected_degree hd))

theorem positive (ht : Current.BoundedTwist) (hn : Tendsto n atTop atTop)
    (hp : ∀ x, (P.source x).Null → x = 0) (u : ℝ) (hu : 0 < u) :
    Positive (P.plane u) := by
  refine ⟨P.plane_symm u, fun x hx => (P.plane_nonneg hu x).lt_of_ne fun h => ?_⟩
  exact hx (hp x (P.null_of_plane ht hn hu h.symm))

end System

end Tower

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
