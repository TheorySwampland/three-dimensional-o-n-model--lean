module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.TimeSection

/-! Local limits at fixed insertion spacing, os/time.md (5)–(6).
For the max norm the actual OS-II distance to the time boundary
is the minimum of the real parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
open OSReconstruction OSReconstruction.OSIIChapterV Filter
open QFTInfra.OsterwalderSchraderAxiom
open scoped Topology

variable {k : ℕ} {z : OSIITimeGapSpace k}

theorem gap_le_re (hz : z ∈ osiiTimeRightHalfPlane k) (j : Fin k) :
    osiiTimeBoundaryDistance k z ≤ (z j).re :=
  osiiTimeBoundaryDistance_le_re hz j

theorem gap_pos [NeZero k] (hz : z ∈ osiiTimeRightHalfPlane k) :
    0 < osiiTimeBoundaryDistance k z :=
  osiiTimeBoundaryDistance_pos (Nat.pos_of_ne_zero (NeZero.ne k)) hz

theorem gap_le_norm [NeZero k] (hz : z ∈ osiiTimeRightHalfPlane k) :
    osiiTimeBoundaryDistance k z ≤ ‖z‖ :=
  (gap_le_re hz 0).trans ((Complex.re_le_norm (z 0)).trans (norm_le_pi_norm z 0))

theorem gap_attained [NeZero k] (hz : z ∈ osiiTimeRightHalfPlane k) :
    ∃ i, osiiTimeBoundaryDistance k z = (z i).re := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun j => (z j).re) Finset.univ_nonempty
  refine ⟨i,le_antisymm (gap_le_re hz i) ?_⟩
  apply (Metric.le_infDist (osiiTimePositiveCone_compl_nonempty
    (Nat.pos_of_ne_zero (NeZero.ne k)))).mpr
  intro y hy
  by_contra! h
  apply hy
  intro j
  have hh := (norm_le_pi_norm ((fun m => (z m).re) - y) j).trans_lt
    (show ‖(fun m => (z m).re) - y‖ < (z i).re by rwa [dist_eq_norm] at h)
  simp only [Pi.sub_apply,Real.norm_eq_abs] at hh
  have hj := (le_abs_self _).trans_lt (hh.trans_le (hi j (Finset.mem_univ j)))
  change 0 < y j
  linarith

theorem lt_gap_iff [NeZero k] (hz : z ∈ osiiTimeRightHalfPlane k) {a : ℝ} :
    a < osiiTimeBoundaryDistance k z ↔ ∀ j, a < (z j).re := by
  obtain ⟨i,hi⟩ := gap_attained hz
  exact ⟨fun h j => h.trans_le (gap_le_re hz j),fun h => hi.symm ▸ h i⟩

def timeWindow (k : ℕ) (t : ℝ) : Set (OSIITimeGapSpace k) :=
  {z | ∀ j, 10*t < (z j).re}

theorem timeWindow_open (k : ℕ) (t : ℝ) : IsOpen (timeWindow k t) := by
  rw [timeWindow,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply j))

theorem timeWindow_subset {t : ℝ} (ht : 0 < t) :
    timeWindow k t ⊆ osiiTimeRightHalfPlane k :=
  fun _ hz j => lt_trans (by positivity) (hz j)

def timeQ (D : ℝ) (z : OSIITimeGapSpace k) : ℝ :=
  D * (Real.log (Real.exp 1 + (k+1 : ℝ)) + Real.log (1 + ‖z‖ / osiiTimeBoundaryDistance k z))

structure TimeWindow (k : ℕ) (C D t : ℝ) where
  complex : OSIITimeGapSpace k → Section43SpatialSpace 2 k → ℂ
  continuous : ContinuousOn (fun p : OSIITimeGapSpace k × Section43SpatialSpace 2 k =>
    complex p.1 p.2) (timeWindow k t ×ˢ Set.univ)
  holomorphic : ∀ y, DifferentiableOn ℂ (fun z => complex z y) (timeWindow k t)
  bound : ∀ z ∈ timeWindow k t, ∀ y, ‖complex z y‖ ≤
    (Real.sqrt (C * (1 + (t⁻¹)^3)))^(k+1) * ((Real.sqrt (2 * timeQ D z))^(k+1) + 1)

def TimeWindow.OnChart {N : ℕ+} {C D t : ℝ} (F : TimeWindow k C D t)
    (d : Kernel N) (l : Fin (k+1) → Fin N) : Prop :=
  ∀ τ : Fin k → ℝ, (∀ j, 10*t < τ j) → ∀ y : Section43SpatialSpace 2 k,
    F.complex (osiiPositiveRealTimeEmbed τ) y =
      (d (k+1) l (diffVarSection 2 k ((nPointTimeSpatialCLE 2 k).symm (τ,y))) : ℂ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
