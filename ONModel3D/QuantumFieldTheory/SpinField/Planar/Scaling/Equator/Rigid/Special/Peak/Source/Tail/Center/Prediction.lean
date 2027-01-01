module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Wall
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive compact field supported inside the wall costs at most
its infinite-volume partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

variable {n : ℕ} {I : Finset Site}

theorem paid_wall (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hf : PositiveSource f B) (hs : F.CoversField f I) (hn : 0 < n)
    (hi : I ⊆ box (n-1)) (hx : Paid I (F.site f) X M) (hj : F.mass f ≤ J) :
    prediction (X * F.weight f) n ≤ M * J := by
  have hd := hi.trans (Cut.box_subset (by omega : n-1 ≤ 4*n))
  rw [(hs.mono hd).weight_eq hρ hf.integrable]
  refine (read_wall hn hi (hs.site_support hρ) hx).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ hj) hx.nonneg)
  refine ge_of_tendsto (Frame.mass_tendsto hν hρ hf.toCompactSource) ?_
  filter_upwards [eventually_ge_atTop (4*n)] with t ht
  exact Price.mass_le (Cut.box_subset ht) (Frame.site_nonneg hρ hf.nonneg)
    ((hs.mono hd).site_support hρ)

theorem mass_bound (h : Center F f X B M J L) (hν : IsFreeBoundaryState betaChi F.ν)
    (hρ : 0 < F.ρ) (k : ℝ) : F.mass (F.removed k 0 f) ≤ J := by
  have hf := h.source.removed F k 0
  refine (Frame.mass_mono hν hρ hf.toCompactSource h.source.toCompactSource hf.nonneg ?_).trans h.mass
  exact fun x => mul_le_of_le_one_right (h.source.nonneg x) (Insertion.cut_mem _ _).2

theorem nonneg (h : Center F f X B M J L) : 0 ≤ M := (h.paid 1 le_rfl).nonneg

theorem bounded (h : Center F f X B M J L) : IsBoundedObservable X :=
  (h.paid 1 le_rfl).bounded

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
