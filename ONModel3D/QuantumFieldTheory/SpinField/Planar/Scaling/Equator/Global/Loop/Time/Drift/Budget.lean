module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Budget.Primitive
import Mathlib.Tactic.Linarith

/-! The same derivative bound controls motion and all fixed-time observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift

open Filter Real Set
open scoped Topology
open MeasureTheory StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q mask cap)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p z α : ℝ}
variable {T e : ℕ → ℝ}

theorem late_aperture (hz : exp z ≤ 1/32) {x : ℝ} {k : ℕ} (hx : x ≤ Window.aperture z k) :
    exp x < 1/16 :=
  lt_of_le_of_lt ((exp_le_exp.mpr (hx.trans
    (sub_le_self _ (mul_nonneg (by norm_num) (Nat.cast_nonneg k))))).trans hz) (by norm_num)

theorem Adjusted.angle (h : Adjusted (entropy ν) α p z T e)
    (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hp : 0 < p) (hz : exp z ≤ 1/32)
    (ht : Monotone T) : Window.Angle (potential (entropy ν) α p) z (1/128) T e := by
  refine ⟨ht,by norm_num,?_⟩
  filter_upwards [h] with k hk t hlate x hx
  have hxe := late_aperture hz hx.2
  exact potential_direction hν ha hp hxe
    (by linarith only [reading_nonneg hν ha hp hxe.le k t,hk t hlate x hx.2])

theorem Adjusted.budget (h : Adjusted (entropy ν) α p z T e)
    (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hp : 0 < p) (hz : exp z ≤ 1/32) :
    Quiet.Budget (Window.table (potential (entropy ν) α p) z)
      (fun k => reading (entropy ν) α p k (Window.aperture z k)) T e 1 := by
  have hx (k : ℕ) : exp (Window.aperture z k) < 1/16 := late_aperture hz le_rfl
  apply Quiet.Budget.of_deriv zero_lt_one
    (fun k => reading_nonneg hν ha hp (hx k).le k)
    (fun k => reading_continuous hν ha hp (hx k).le k)
  filter_upwards [h] with k hk t hlate
  have hh := potential_rates hν ha hp (hx k) t
  have hd : HasDerivAt (potential (entropy ν) α p ∘ fun v => (v, Window.aperture z k))
      (fderiv ℝ (potential (entropy ν) α p) (t, Window.aperture z k) (1,0)) t :=
    hh.diff.hasFDerivAt.comp_hasDerivAt (l := potential (entropy ν) α p)
      (f := fun v => (v,Window.aperture z k)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t _))
  rw [hh.speed] at hd
  refine ⟨_,hd,?_⟩
  have ha' := smooth_nonneg ha (profile_order hν hp (hx k).le) t
  rw [one_mul]
  linarith only [ha', hk t hlate _ le_rfl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift
end
