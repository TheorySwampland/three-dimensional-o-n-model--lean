module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Pack

/-!
# Two-site tests and a lattice mirror at physical height two
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Critical.Interaction hiding radius
open Construction QFTInfra.CFT QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {K : Kernel 2} {Δ B ε : ℝ} {μ : FieldLaw 2} {S : Scaling.LatticeFamily}
    {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}

open ContactGrid (spinWord spinWord_bounded)
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection)

namespace Outside

variable {m : ℕ} {n : ℕ → ℕ} {c : Part} {Z : Gap.Local c n}
    {G : ScalarStressKernel 2 (Fin 2)} {p : ℝ} {y : Config 2 (m+1)}

open Plane (Atom)

def grid (k : ℕ) (x : Config 2 m) : Fin m → Site := meshSite (k-1) ∘ x

def level (k : ℕ) : ℤ := 4 * (k : ℤ)

theorem grid_limit (x : Config 2 m) :
    Tendsto (fun k => position (mesh k) ∘ grid k x) atTop (𝓝 x) :=
  (tendsto_meshConfig x).comp (tendsto_sub_atTop_nat 1)

theorem grid_plane {k : ℕ} (hk : 0 < k) (v : Site) :
    position (mesh k) ((Normal.axis 2).mirror (level k) v) =
      plane 2 (position (mesh k) v) := by
  rw [Normal.axis_mirror]
  funext i
  by_cases hi : i = 2
  · subst i
    simp [plane, position, axisReflection, level, mesh_val hk]
    field_simp
    ring
  · simp [plane, position, axisReflection, hi]

theorem mirror_limit (x : Config 2 m) :
    Tendsto (fun k => position (mesh k) ∘ (Normal.axis 2).mirror (level k) ∘ grid k x)
      atTop (𝓝 (plane 2 ∘ x)) := by
  have hc : Continuous (plane 2) := continuous_id.update 2 (by fun_prop)
  refine tendsto_pi_nhds.mpr fun i =>
    ((hc.tendsto _).comp (tendsto_pi_nhds.mp (grid_limit x) i)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk using (grid_plane hk _).symm

theorem mesh_level {k : ℕ} (hk : 0 < k) :
    (level k : ℝ) * (mesh k).val = 4 := by
  rw [level, mesh_val hk]
  push_cast
  field_simp

theorem below (a : Atom) (i : Fin 2) : a.point i 2 < 1 := by
  have hu := Scaling.Collision.norm_le_radius (a.point i)
  rw [Stress.Geometry.interaction_radius] at hu
  have hh : |a.point i 2| ≤ ‖a.point i‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm (a.point i) 2
  exact ((le_abs_self _).trans (hh.trans (hu.trans (a.inner i)))).trans_lt (by norm_num)

theorem grid_below (a : Atom) :
    ∀ᶠ k in atTop, ∀ i, (Normal.axis 2).ht (grid k a.point i) ≤ level k := by
  refine eventually_all.mpr fun i => ?_
  have hi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (grid_limit a.point) i) 2
  filter_upwards [eventually_gt_atTop 0, hi.eventually_le_const (below a i)] with k hk he
  rw [Normal.axis_ht]
  change (mesh k).val * (grid k a.point i 2 : ℝ) ≤ 1 at he
  have hw : (2:ℝ) * grid k a.point i 2 ≤ level k := by
    apply le_of_mul_le_mul_right _ (mesh k).property
    rw [mesh_level hk]
    linarith
  exact_mod_cast hw

def joint (a b : Atom) (k : ℕ) : Fin 4 → Site :=
  Fin.append ((Normal.axis 2).mirror (level k) ∘ grid k a.point) (grid k b.point)

theorem joint_limit (a b : Atom) :
    Tendsto (fun k => position (mesh k) ∘ joint a b k)
      atTop (𝓝 (Fin.append (plane 2 ∘ a.point) b.point)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  change Fin (2+2) at i
  cases i using Fin.addCases with
  | left i =>
    simp only [Function.comp_apply, joint, Fin.append_left]
    exact tendsto_pi_nhds.mp (mirror_limit a.point) i
  | right i =>
    simp only [Function.comp_apply, joint, Fin.append_right]
    exact tendsto_pi_nhds.mp (grid_limit b.point) i

end Outside


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
