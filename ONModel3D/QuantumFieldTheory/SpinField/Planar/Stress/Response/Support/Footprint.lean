module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Margin

/-! Physical supports of ordinary and external report windows. The
support is a finite set of spin sites and includes the cell averaging
error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation
open OrderedPhase.Wick (axisDerivative exists_test_lipschitz_bound)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative)
open scoped Topology ContDiff
open Metric Mesh
open StatisticalMechanics.Stiffness.Joint (tsupport_axisDerivative_subset)


variable {b : Spacing} {x : Point 2} {h r : ℝ} {i : Site} {n : ℕ}

def patch (b : Spacing) (x : Point 2) (r : ℝ) : Finset Site :=
  (box ⌈(‖x‖ + r) / b.val⌉₊).filter fun i => ‖position b i - x‖ ≤ r

theorem mem_patch : i ∈ patch b x r ↔ ‖position b i - x‖ ≤ r := by
  rw [patch, Finset.mem_filter]
  apply and_iff_right_of_imp
  intro hi
  rw [mem_box_norm]
  refine le_trans ?_ (Nat.le_ceil _)
  rw [le_div_iff₀' b.property, ← Grid.norm_embed]
  have hp : b.val * ‖Grid.embed i‖ = ‖position b i‖ := by
    change _ = ‖b.val • Grid.embed i‖
    rw [norm_smul, Real.norm_of_nonneg b.property.le]
  rw [hp, add_comm ‖x‖ r]
  exact (norm_le_norm_sub_add _ x).trans (add_le_add hi le_rfl)

theorem profile_support (hh : 0 < h) (hb : b.val ≤ h) :
    tsupport ⇑(Probe.profile b h) ⊆ closedBall 0 (8*h) := by
  have hs : tsupport ⇑(Probe.window h) ⊆ cthickening (7*h) ({0} : Set (Point 2)) := by
    rw [cthickening_singleton _ (by positivity)]
    simpa only [abs_of_pos hh] using! Probe.support_bump h
  have ha := Cell.average_support (Probe.window h) b.val
  rw [abs_of_pos b.property] at ha
  rw [← cthickening_singleton _ (by positivity)]
  exact ha.trans ((cthickening_subset_of_subset _ hs).trans
    ((cthickening_cthickening_subset b.property.le (by positivity) _).trans
      (cthickening_mono (by linarith) _)))

theorem sample_depends (z : Spacing → Spacing) (x : Point 2) {f : RealTest}
    (hf : tsupport ⇑f ⊆ closedBall 0 r) :
    DependsOn (Probe.sample z b f x) (patch b x r : Set Site) := by
  intro σ τ hστ
  unfold Probe.sample
  apply tsum_congr
  intro i
  by_cases hi : i ∈ patch b x r
  · rw [hστ i hi]
  have hz : f (position b i - x) = 0 := by
    by_contra he
    exact hi (mem_patch.mpr (by
      simpa only [mem_closedBall, dist_zero_right] using hf (subset_tsupport _ he)))
  rw [hz, zero_mul, zero_mul]

theorem signal_depends (z : Spacing → Spacing) (x : Point 2) (hh : 0 < h) (hb : b.val ≤ h) :
    DependsOn (Probe.signal z b h x) (patch b x (8*h) : Set Site) :=
  sample_depends z x (profile_support hh hb)

theorem speed_depends (z : Spacing → Spacing) (x : Point 2) (hh : 0 < h)
    (hb : b.val ≤ h) (j : Fin 3) :
    DependsOn (Probe.speed z b h j x) (patch b x (8*h) : Set Site) :=
  fun _ _ he => congrArg Neg.neg
    (sample_depends z x ((tsupport_axisDerivative_subset j _).trans (profile_support hh hb)) he)

theorem moving_depends (z : Spacing → Spacing) (x : Point 2) (hh : 0 < h)
    (hb : b.val ≤ h) (d : Posterior.Axis) :
    DependsOn (Probe.moving z b h x d) (patch b x (8*h) : Set Site) := by
  unfold Probe.moving
  split
  · exact speed_depends z x hh hb _
  · exact fun _ _ _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Support
end
