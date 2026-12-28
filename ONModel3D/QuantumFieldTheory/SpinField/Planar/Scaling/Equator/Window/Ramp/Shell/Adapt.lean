module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Make
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Relative
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! Apply the local relative bound with the retained white panel.
The multiplicative constant depends on the fixed motion bound only.
All meshes and all shell heights share the same threshold. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics Filter
open Budget.Plan (Grid Reserve)
open Budget.Plan.Scale (precision precision_pos)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report

variable {ν : Channel.State} {J : ℕ} {M α C κ : ℝ} {a : Reserve α J}

theorem replacement (hν : IsFreeBoundaryState betaChi ν) (hM : 1 ≤ M)
    (hr : a.shell ν C (max 1 (M * (4*slidingConstant))) κ) :
    ∀ᶠ m : ℝ in atTop, ∀ {n B p q : ℕ} {δ : ℝ} {hδ : 0 < δ}
      {g : Problem n M δ m B} {i : Fin n} (w : Draw g hδ i ν a C p q 4), 0 < B →
      ∀ v ∈ cube (Fin n), w.t.Replaced w.U g.μ (boxSum ν B) g.W g.P
        (truth g.J ∪ (g.retained i v w.W).read) (g.active v w.W) w.W κ := by
  obtain ⟨z,hz⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop z,eventually_ge_atTop M,
    bills hν Current.bounded_twist] with m hm hm' he
  intro n B p q δ hδ g i w hb v hv
  have ht := Threshold.boxSum_pos hν g.R
  have hs := precision_pos hν w.t.α w.t.resolution.inner (hb.trans_le g.unit_le)
  have hL := zero_lt_two.trans_le w.selected.large
  have hM' := zero_lt_one.trans_le hM
  have hdis := (g.cost_order hδ i).1.mono_right (w.ring.trans (g.ring_outer hδ i))
  have hu := (w.upper_rate hν hb hM'.le).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _) (div_nonneg hs.le ht.le))
  exact hz _ (hm.trans w.selected_ratio) (Λ := g.Λ) (V := g.W) (J₀ := g.J) (P := g.P)
    w.t (g.coreGap hδ i) g.σ (boxSum ν B) (M*g.L) (g.retained i v w.W) (g.active v w.W)
    w.alignment w.width (w.small.trans (Nat.cast_le.mpr g.unit_le))
    (g.in_region hb) g.contains (union_subset (union_subset g.jin w.room) g.P_local)
    hdis (g.retained_disjoint i v w.ring) (g.retained_fits i hv w.W) (g.active_fits i hv w.ring)
    (Threshold.boxSum_pos hν B) (Threshold.boxSum_mono hν g.unit_le)
    (mul_nonneg hM'.le hL.le) hu (he hM hm' w hb v hv).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
