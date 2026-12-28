module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Real
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Tactic.Linarith

/-! Compactness of the finite-arm secants on the open positive axis.
Boundedness at a single positive length and the two order inequalities
give both pointwise boundedness and equicontinuity. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse

open Filter Set
open scoped Topology

/-- The secant decreases and the undivided arm increases. -/
structure OrderedArm (q : ℝ → ℝ) : Prop where
  nonneg : ∀ x : ℝ, 0 < x → 0 ≤ q x
  secant : AntitoneOn q (Ioi 0)
  arm : MonotoneOn (fun x => x * q x) (Ioi 0)

namespace OrderedArm

variable {q : ℝ → ℝ} {x y v B : ℝ}

theorem bound (h : OrderedArm q) (hv : 0 < v) (hb : q v ≤ B) (hx : 0 < x) :
    q x ≤ max B (v * B / x) := by
  rcases le_total v x with hle | hle
  · exact (h.secant hv hx hle).trans (hb.trans (le_max_left _ _))
  apply le_trans _ (le_max_right _ _)
  exact (le_div_iff₀' hx).mpr ((h.arm hx hv hle).trans (mul_le_mul_of_nonneg_left hb hv.le))

/-- The modulus only uses the secant at the center. -/
theorem variation (h : OrderedArm q) (hx : 0 < x) (hy : 0 < y) :
    |q x - q y| * y ≤ |x - y| * q x := by
  rcases le_total x y with hxy | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (h.secant hx hy hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith only [h.arm hx hy hxy]
  · rw [abs_of_nonpos (sub_nonpos.mpr (h.secant hy hx hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)]
    linarith only [h.arm hy hx hxy]

variable {f : ℕ → ℝ → ℝ}

private abbrev Length := ↥(Ioi (0 : ℝ))

private theorem family (h : ∀ n, OrderedArm (f n)) (hv : 0 < v) (hb : ∀ n, f n v ≤ B) :
    Equicontinuous (fun n (x : Length) => f n x.val) := by
  intro x
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  let A := max B (v * B / x.val)
  have hc : ContinuousAt (fun y : Length => |x.val - y.val| * A / y.val) x :=
    (((continuousAt_const.sub continuous_subtypeVal.continuousAt).abs).mul_const A).div
      continuous_subtypeVal.continuousAt (ne_of_gt x.property)
  have he := hc.tendsto.eventually_lt_const (show |x.val - x.val| * A / x.val < ε by simpa using hε)
  filter_upwards [he] with y hy n
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ((le_div_iff₀ (show 0 < y.val from y.property)).mpr ?_) hy
  exact ((h n).variation x.property y.property).trans
    (mul_le_mul_of_nonneg_left ((h n).bound hv (hb n) x.property) (abs_nonneg _))

/-- Extract all positive arm lengths on one subsequence, locally
uniformly on the positive axis. There is no requirement at zero. -/
theorem extract (h : ∀ n, OrderedArm (f n)) (hv : 0 < v) (hb : ∀ n, f n v ≤ B) :
    ∃ (k : ℕ → ℕ) (q : ℝ → ℝ), StrictMono k ∧
      TendstoLocallyUniformlyOn (f ∘ k) q atTop (Ioi 0) := by
  have : LocallyCompactSpace Length := isOpen_Ioi.locallyCompactSpace
  have he := family h hv hb
  let g : ℕ → C(Length, ℝ) := fun n => ⟨fun x => f n x.val, he.continuous n⟩
  have hc : Equicontinuous (ContinuousMap.toFun ∘ ((↑) : range g → C(Length, ℝ))) := by
    intro x
    refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (he x) ε hε] with y hy i
    obtain ⟨n, hn⟩ := i.property
    change dist (i.val x) (i.val y) < ε
    rw [← hn]
    exact hy n
  have ht : T2Space (UniformOnFun Length ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  have hcompact : IsCompact (closure (range g)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K | IsCompact K}) (F := ContinuousMap.toFun) (fun _ hK => hK)
      ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
      (fun K _ => hc.equicontinuousOn K) ?_
    intro _ _ x _
    refine ⟨Icc 0 (max B (v * B / x.val)), isCompact_Icc, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact ⟨(h n).nonneg _ x.property, (h n).bound hv (hb n) x.property⟩
  obtain ⟨p, _, k, hk, hp⟩ := hcompact.tendsto_subseq
    (x := g) (fun n => subset_closure (mem_range_self n))
  let q (u : ℝ) := if hu : 0 < u then p ⟨u, hu⟩ else 0
  refine ⟨k, q, hk, tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr ?_⟩
  have eq : q ∘ ((↑) : Length → ℝ) = p := by
    funext x
    simp only [Function.comp_apply, q, dite_eq_left (show 0 < x.val from x.property)]
  rw [eq]
  exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hp

end OrderedArm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse
