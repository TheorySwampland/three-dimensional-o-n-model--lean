module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeWindow

/-! Gluing at different insertion spacings in os/time.md.
The real trace is shared by every intersecting pair of windows.
Choose a fixed window locally for both continuity and holomorphy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
open OSReconstruction OSReconstruction.OSIIChapterV Filter
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

variable {k : ℕ} {N : ℕ+} {C D t u : ℝ} {d : Kernel N} {l : Fin (k+1) → Fin N}

theorem timeWindow_convex (k : ℕ) (t : ℝ) : Convex ℝ (timeWindow k t) := by
  rw [timeWindow,Set.ofPred_forall]
  apply convex_iInter
  intro j
  exact convex_halfSpace_gt (f := fun z : OSIITimeGapSpace k => (z j).re)
    ⟨fun _ _ => rfl,fun _ _ => by simp⟩ _

theorem TimeWindow.OnChart.agree {F : TimeWindow k C D t} {G : TimeWindow k C D u}
    (hF : F.OnChart d l) (hG : G.OnChart d l)
    {z : OSIITimeGapSpace k} (ht : z ∈ timeWindow k t) (hu : z ∈ timeWindow k u)
    (y : Section43SpatialSpace 2 k) : F.complex z y = G.complex z y := by
  let U := timeWindow k t ∩ timeWindow k u
  have ho : IsOpen U := (timeWindow_open k t).inter (timeWindow_open k u)
  have hc : IsConnected U :=
    ((timeWindow_convex k t).inter (timeWindow_convex k u)).isConnected ⟨z,ht,hu⟩
  have hr : Continuous (SCV.realToComplex (m := k)) :=
    continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)
  have hn : (SCV.realToComplex ⁻¹' U).Nonempty :=
    ⟨fun i => (z i).re,fun i => ht i,fun i => hu i⟩
  apply sub_eq_zero.mp
  refine SCV.identity_theorem_totally_real ho hc
    (((F.holomorphic y).mono Set.inter_subset_left).sub
      ((G.holomorphic y).mono Set.inter_subset_right))
    (ho.preimage hr) hn (fun _ h => h) ?_ z ⟨ht,hu⟩
  intro τ hτ
  exact sub_eq_zero.mpr ((hF τ (fun i => hτ.1 i) y).trans (hG τ (fun i => hτ.2 i) y).symm)

variable [NeZero k]

theorem mem_timeWindow_gap {z : OSIITimeGapSpace k} (hz : z ∈ osiiTimeRightHalfPlane k) :
    z ∈ timeWindow k (osiiTimeBoundaryDistance k z / 12) :=
  (lt_gap_iff hz).mp (by linarith [gap_pos hz])

open scoped Classical in
def joinedTime (F : ∀ t : ℝ, 0 < t → TimeWindow k C D t)
    (z : OSIITimeGapSpace k) (y : Section43SpatialSpace 2 k) : ℂ :=
  if hz : z ∈ osiiTimeRightHalfPlane k then
    (F (osiiTimeBoundaryDistance k z / 12) (div_pos (gap_pos hz) (by norm_num))).complex z y
  else 0

variable {F : ∀ t : ℝ, 0 < t → TimeWindow k C D t}

theorem joinedTime_apply {z : OSIITimeGapSpace k} (hz : z ∈ osiiTimeRightHalfPlane k)
    (y : Section43SpatialSpace 2 k) :
    joinedTime F z y =
      (F (osiiTimeBoundaryDistance k z / 12) (div_pos (gap_pos hz) (by norm_num))).complex z y := by
  rw [joinedTime,dite_eq_left hz]

theorem joinedTime_local (hF : ∀ t ht, (F t ht).OnChart d l) {z : OSIITimeGapSpace k}
    (ht : 0 < t) (hz : z ∈ timeWindow k t) (y : Section43SpatialSpace 2 k) :
    joinedTime F z y = (F t ht).complex z y := by
  have hu := timeWindow_subset ht hz
  rw [joinedTime_apply hu]
  exact (hF _ _).agree (hF t ht) (mem_timeWindow_gap hu) hz y

theorem joinedTime_continuous (hF : ∀ t ht, (F t ht).OnChart d l) :
    ContinuousOn (fun p : OSIITimeGapSpace k × Section43SpatialSpace 2 k => joinedTime F p.1 p.2)
      (osiiTimeRightHalfPlane k ×ˢ Set.univ) := by
  intro p hp
  let t := osiiTimeBoundaryDistance k p.1 / 12
  have ht : 0 < t := div_pos (gap_pos hp.1) (by norm_num)
  have hU : timeWindow k t ×ˢ (Set.univ : Set (Section43SpatialSpace 2 k)) ∈ 𝓝 p :=
    ((timeWindow_open k t).prod isOpen_univ).mem_nhds ⟨mem_timeWindow_gap hp.1,hp.2⟩
  apply ContinuousAt.continuousWithinAt
  apply ((F t ht).continuous.continuousAt hU).congr_of_eventuallyEq
  filter_upwards [hU] with q hq using joinedTime_local hF ht hq.1 q.2

theorem joinedTime_holomorphic (hF : ∀ t ht, (F t ht).OnChart d l)
    (y : Section43SpatialSpace 2 k) :
    DifferentiableOn ℂ (fun z => joinedTime F z y) (osiiTimeRightHalfPlane k) := by
  intro z hz
  let t := osiiTimeBoundaryDistance k z / 12
  have ht : 0 < t := div_pos (gap_pos hz) (by norm_num)
  have hU := (timeWindow_open k t).mem_nhds (mem_timeWindow_gap hz)
  apply DifferentiableAt.differentiableWithinAt
  apply (((F t ht).holomorphic y).differentiableAt hU).congr_of_eventuallyEq
  filter_upwards [hU] with w hw using joinedTime_local hF ht hw y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
