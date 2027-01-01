module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Fits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Distant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

/-! Uniform control of the phase on the ordinary part of the
density and on the annuli outside the containing sphere. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (Rooted Hulled Tuning pad clearance resize)
open Network.Flow.Frame (wrap shellsOnly)

variable {N : Tuning κ} {p : Hulled} {q : Sphere} {y : Point 2} {n a : ℕ} {R : ℝ}

def reachCost (F : Frame κ) (N : Tuning κ) (a : ℕ) :=
  log 2 + (log (F.period ^ N.hollow) + log (F.ratio.val ^ (a+1)))

theorem outerRadius (F : Frame κ) (N : Tuning κ) (a n : ℕ) (hq : Fits R q) {w : Family}
    (hw : Boxed R q.1 w)
    (hy : radius (y-q.1) ≤ q.2.val * F.period^N.hollow * F.ratio.val^(n+a+1)) :
    |log (clearance w y)| ≤ reachCost F N a + R + n * log F.ratio.val := by
  let u := log (F.period ^ N.hollow)
  let v := log (F.ratio.val ^ (a+1))
  have hu : 0 ≤ u := Real.log_nonneg (one_le_pow₀ F.period_gt.le)
  have hv : 0 ≤ v := Real.log_nonneg (one_le_pow₀ F.ratio_ge)
  have hB : 0 ≤ n * log F.ratio.val :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg F.ratio_ge)
  have hh : R ≤ R + u + (n * log F.ratio.val + v) :=
    (le_add_of_nonneg_right hu).trans (le_add_of_nonneg_right (add_nonneg hB hv))
  have hb : exp (R + u + (n * log F.ratio.val + v)) =
      exp R * F.period^N.hollow * F.ratio.val^(n+a+1) := by
    unfold u v
    rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_natCast_mul,
      Real.exp_log F.ratio.property,Real.exp_log (pow_pos F.period_pos _),
      Real.exp_log (pow_pos F.ratio.property _),← pow_add,add_assoc n a 1]
  have hp : radius (y-q.1) ≤ exp (R + u + (n * log F.ratio.val + v)) := by
    rw [hb]
    exact hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hq.bounds.2 (pow_pos F.period_pos _).le)
      (pow_pos F.ratio.property _).le)
  refine ((hw.mono hh).distance (hq.nonneg.trans hh) hp).trans_eq ?_
  change log 2 + (R + u + (n * log F.ratio.val + v)) =
    log 2 + (u + v) + R + n * log F.ratio.val
  ring

def extent (F : Frame κ) (p : Hulled) := height F (pad p.1 p.2)

theorem measurable_extent (F : Frame κ) : Measurable (extent F) :=
  (measurable_height F).comp Flow.measurable_pad

theorem bulk_radius (h : (p,y) ∈ F.bulkSet N) :
    |log (clearance p.1 y)| ≤ reachCost F N 0 + extent F p + (0:ℕ) * log F.ratio.val := by
  refine outerRadius F N 0 0 (fits_pad F p.1 p.2) (boxed_pad F p.1 p.2) (h.1.le.trans ?_)
  exact le_mul_of_one_le_right (mul_pos p.2.2.property (pow_pos F.period_pos _)).le
    (one_le_pow₀ F.ratio_ge)

theorem wrap_radius (h : ((p,n),y) ∈ F.beyond N Prod.snd 0) :
    |log (clearance (wrap (p,n)) y)| ≤ reachCost F N 0 + extent F p + n * log F.ratio.val := by
  have hq := fits_pad F p.1 p.2
  exact outerRadius F N 0 n hq ((boxed_pad F p.1 p.2).join (hq.ring n)) h.2.le

theorem ring_radius (h : ((p,n),y) ∈ F.beyond N Prod.snd 0) :
    |log (clearance (shellsOnly (p,n)) y)| ≤
      reachCost F N 0 + extent F p + n * log F.ratio.val := by
  have hq := fits_pad F p.1 p.2
  exact outerRadius F N 0 n hq (hq.ring n) h.2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

/-! For each fixed template the entire family of outer annuli has
one initial budget. This budget is measurable in the sphere. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

open Filter Network
open scoped Topology

variable {k : ℕ} {τ : ℝ}

open Network.Flow (Wide Frame Symbol)
open MeasureTheory

variable {P Q : Type*} [MeasurableSpace P] [MeasurableSpace Q]
    {κ : Type*} {F : Frame κ} {o : F.Tables}

open Network.Flow (Family Item Sphere breadth)
open Real (log exp)
open QFTInfra.Foundation (Point radius)

open Network.Flow (Rooted Hulled Tuning pad clearance resize)
open Network.Flow.Frame (wrap shellsOnly)

variable {N : Tuning κ} {p : Hulled} {q : Sphere} {y : Point 2} {n a : ℕ} {R : ℝ}

def coreHeight (F : Frame κ) (i : Fin F.ends.count) (q : Sphere) :=
  height F (pad ((F.ends.inner i).at F.ends.unit q) (resize F.ratio q))

def templateCost (F : Frame κ) (i : Fin F.ends.count) (q : Sphere) :=
  coreHeight F i q + |log q.2.val|

theorem measurable_templateCost (F : Frame κ) (i : Fin F.ends.count) :
    Measurable (templateCost F i) :=
  ((measurable_height F).comp (Flow.measurable_pad.comp
    (((F.ends.inner i).measurable_at F.ends.unit).prodMk (Flow.measurable_resize F.ratio)))).add
      (Real.measurable_log.comp (measurable_subtypeVal.comp measurable_snd)).abs

theorem template_radius (i : Fin F.ends.count) (h : ((q,n),y) ∈ F.beyond N id 1) :
    |log (clearance (F.core' i (q,n)) y)| ≤
      reachCost F N 1 + templateCost F i q + n * log F.ratio.val := by
  let v := (F.ends.inner i).at F.ends.unit q
  let u := resize F.ratio q
  have hq : Fits (templateCost F i q) q :=
    le_add_of_nonneg_left (height_nonneg F (pad v u))
  have hu : coreHeight F i q ≤ templateCost F i q := le_add_of_nonneg_right (abs_nonneg _)
  exact outerRadius F N 1 n hq (((boxed_pad F v u).join ((fits_pad F v u).ring n)).mono hu) h.2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Time

end
