module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.CutoffLimit
import OSReconstruction.SCV.LocallyUniformLimit

/-! On a fixed time window the threshold is locally bounded. The
cutoff limit is jointly continuous and holomorphic in all time gaps
at once. This produces the window required for gluing in t. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain

open Rotation OSReconstruction Real
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)

variable {N : ℕ+} {M : MomentFamily N} {K : Rotation.Kernel N}
  {h : Reflected M (coordinateFieldMirror 0)} {V : PointFamily h K}
  (A : TimeCutoff V) {k : ℕ} {t q : ℝ}

open Filter
open Vacuum (timeWindow timeQ)
open scoped Topology

variable [NeZero k]

theorem continuous_timeQ (D : ℝ) (ht : 0 < t) :
    ContinuousOn (timeQ (k := k) D) (timeWindow k t) := by
  have hc : Continuous (osiiTimeBoundaryDistance k) :=
    (Metric.continuous_infDist_pt (osiiTimePositiveCone k)ᶜ).comp
      (continuous_pi fun j => Complex.continuous_re.comp (continuous_apply j))
  have hr : ContinuousOn (fun z : OSIITimeGapSpace k => 1 + ‖z‖ / osiiTimeBoundaryDistance k z)
      (timeWindow k t) :=
    continuousOn_const.add (continuous_norm.continuousOn.div₀ hc.continuousOn
      (fun _ hz => (Vacuum.gap_pos (Vacuum.timeWindow_subset ht hz)).ne'))
  have hn : ∀ z ∈ timeWindow k t, 1 + ‖z‖ / osiiTimeBoundaryDistance k z ≠ 0 := by
    intro z hz
    have hp := Vacuum.gap_pos (Vacuum.timeWindow_subset ht hz)
    positivity
  exact continuousOn_const.mul (continuousOn_const.add (hr.log hn))

theorem locally_uniform (hd : ChartDensity M K) (ht : 0 < t) (l : Fin (k+1) → Fin N) :
    TendstoLocallyUniformlyOn
      (fun n (p : OSIITimeGapSpace k × Section43SpatialSpace 2 k) => dyadic A t l n p.1 p.2)
      (fun p => value A t l p.1 p.2) atTop (timeWindow k t ×ˢ Set.univ) := by
  let X := OSIITimeGapSpace k × Section43SpatialSpace 2 k
  let U : Set X := timeWindow k t ×ˢ Set.univ
  let Q (p : X) := timeQ (coefficient A) p.1
  have hc : ContinuousOn Q U := (continuous_timeQ (coefficient A) ht).comp
    continuous_fst.continuousOn (fun _ hp => hp.1)
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε hε p hp
  have htq : ∀ᶠ r in 𝓝[U] p, Q r < Q p + 1 :=
    (hc p hp).eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨U ∩ {r | Q r < Q p + 1},inter_mem self_mem_nhdsWithin htq,?_⟩
  filter_upwards [scale_eventually (coefficient_one A) (k+1) (Q p + 1),
    (geometric_zero ((sqrt (A.B t))^(k+1))).eventually (gt_mem_nhds hε)] with j hj hj'
  intro r hr
  have hq : Q r ≤ scale (coefficient A) (k+1) j := le_trans (le_of_lt hr.2) hj
  exact lt_of_le_of_lt (convergence A hd ht l hr.1.1 r.2 hq).2 hj'

theorem value_continuous (hd : ChartDensity M K) (ht : 0 < t) (l : Fin (k+1) → Fin N) :
    ContinuousOn (fun p : OSIITimeGapSpace k × Section43SpatialSpace 2 k => value A t l p.1 p.2)
      (timeWindow k t ×ˢ Set.univ) := by
  refine (locally_uniform A hd ht l).continuousOn (Eventually.frequently (Eventually.of_forall ?_))
  intro n
  exact (cutoff_continuous A t l (scale (coefficient A) (k+1) n)).mono
    (fun _ hp => ⟨window_region ht hp.1,hp.2⟩)

theorem value_holomorphic (hd : ChartDensity M K) (ht : 0 < t) (l : Fin (k+1) → Fin N)
    (y : Section43SpatialSpace 2 k) :
    DifferentiableOn ℂ (fun z => value A t l z y) (timeWindow k t) := by
  have hu := (locally_uniform A hd ht l).comp (fun z => (z,y))
    (t := timeWindow k t) (fun _ hz => ⟨hz,Set.mem_univ _⟩)
    (continuous_id.prodMk continuous_const).continuousOn
  refine hu.differentiableOn_fin (Eventually.of_forall ?_) (Vacuum.timeWindow_open k t)
  intro n
  exact (cutoff_holomorphic A t l (scale (coefficient A) (k+1) n) y).mono (window_region ht)

def window (hd : ChartDensity M K) (l : Fin (k+1) → Fin N) (t : ℝ) (ht : 0 < t) :
    Vacuum.TimeWindow k A.C (coefficient A) t where
  complex := value A t l
  continuous := value_continuous A hd ht l
  holomorphic := value_holomorphic A hd ht l
  bound := fun _ hz => value_bound A hd ht l hz

theorem window_onChart (hd : ChartDensity M K) (l : Fin (k+1) → Fin N)
    (t : ℝ) (ht : 0 < t) : (window A hd l t ht).OnChart K l :=
  fun _ hτ y => value_real A hd ht l hτ y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Chain
end
