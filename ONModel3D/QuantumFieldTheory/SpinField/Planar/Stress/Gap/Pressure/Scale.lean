module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Construct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Signal.Quadratic
import Mathlib.Tactic.Linarith

/-!
# Choosing the common physical radius

The report radius is a fixed small fraction of the inverse mesh.
This puts the second insertion beyond both comparison cubes and
keeps the magnetic window separate from both limiting endpoints.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure

open Critical NonGaussian MeasureTheory Filter Scaling
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C D v : ℝ}
    {n : ℕ → ℕ} {m r : ℕ} {X : ℕ → Observable}

open Report (size extent)

variable {U V : PointSource n} {x : ℕ → Site} {y : Point 2}

theorem distant (hn : Tendsto n atTop atTop) (hv : 0 < v) (hd : 16*extent 128 v < ‖y‖)
    (hx : Tendsto (fun j => position (mesh (n j)) (x j)) atTop (𝓝 y)) :
    ∀ᶠ j in atTop, 16 * ((2*(128*size v (n j)) : ℕ) : ℝ) < ‖x j‖ := by
  filter_upwards [hn.eventually (eventually_gt_atTop 0), hx.norm.eventually_const_lt hd] with j hj he
  rw [show ‖position (mesh (n j)) (x j)‖ = (mesh (n j)).val * ‖x j‖ from
    norm_sample_site _ _, mesh_val hj, ← div_eq_inv_mul] at he
  have hh := (lt_div_iff₀ (Nat.cast_pos.mpr hj)).mp he
  refine lt_of_le_of_lt ?_ hh
  unfold size extent
  push_cast
  linarith only [Nat.floor_le (show 0 ≤ v * (n j : ℝ) by positivity)]

theorem frames_at_scale (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hu : U.Degree 3) (hv : V.Degree 3)
    (hi : U.Singlet) (hy : y ≠ 0)
    (hx : Tendsto (fun j => position (mesh (n j)) (x j)) atTop (𝓝 y)) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ extent 128 v < ‖y‖ ∧
      ∀ᶠ j in atTop, Nonempty (Frame ν (size v (n j)) (U.X j)
        (fun σ => V.X j (moveSpin (x j) σ)) C) := by
  obtain ⟨A,hA,ha⟩ := hu
  obtain ⟨B,hB,hb⟩ := hv
  have hs : ∀ᶠ v : ℝ in 𝓝[>] 0, 16 * extent 128 v < ‖y‖ := by
    have hl : Tendsto (fun v : ℝ => 16 * extent 128 v) (𝓝[>] 0) (𝓝 0) := by
      have hg : Tendsto (fun v : ℝ => v) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [extent, mul_zero] using
        (((hg.const_mul 64).const_mul (2 * (128:ℕ) : ℝ)).const_mul 16)
    exact hl.eventually_lt_const (norm_pos_iff.mpr hy)
  have hp : ∀ᶠ v : ℝ in 𝓝[>] 0, 0 < v := self_mem_nhdsWithin
  obtain ⟨v,hv,hsmall,hu,hv'⟩ := (hp.and (hs.and (ha.and hb))).exists
  obtain ⟨D,hD,hd⟩ := frames hν ht
  let M := max 1 (max (A*v^(-(3:ℝ))) (B*v^(-(3:ℝ))))
  have hM : 1 ≤ M := le_max_left _ _
  have hM' := zero_lt_one.trans_le hM
  have he : 0 ≤ extent 128 v := by unfold extent; positivity
  refine ⟨v,D*M,hv,mul_pos hD hM',by linarith,?_⟩
  filter_upwards [hu,hv',distant hn hv hsmall hx, U.support_fraction hv,
    V.support_fraction hv, (fraction_grows hn hv).eventually hd] with j hu hv' hx hu' hv'' hh
  exact hh (x j) hx (U.X j) (V.X j) (hi j) (dependsOn_box_mono hu' (U.support _))
    (V.bounded j) (dependsOn_box_mono hv'' (V.support _)) M hM
    (hu.trans (le_max_of_le_right (le_max_left _ _)))
    (hv'.trans (le_max_of_le_right (le_max_right _ _)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Pressure
end
