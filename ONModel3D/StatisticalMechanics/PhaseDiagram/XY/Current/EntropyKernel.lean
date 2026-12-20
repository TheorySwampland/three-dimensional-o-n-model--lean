module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyNormalization

/-! The interior resampling kernel at a fixed interface. Every feasible
interface has a finite positive normalizer. At an infeasible interface
the kernel is completed by a point mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label

open MeasureTheory ProbabilityTheory

variable {S : Finset Site} {β : ℝ}

theorem localWeight_zero_of_infeasible {q : Interface S} (h : ¬ ∃ z, LocalValid q z)
    (β : ℝ) (z : Region S S) : localWeight β q z = 0 :=
  ite_eq_right (fun hz => h ⟨z,hz⟩)

theorem localPartition_zero_of_infeasible {q : Interface S} (h : ¬ ∃ z, LocalValid q z)
    (β : ℝ) : localPartition β q = 0 := by
  simp only [localPartition,localWeight_zero_of_infeasible h,tsum_zero]

theorem localPartition_pos_iff (hβ : 0 < β) (q : Interface S) :
    0 < localPartition β q ↔ ∃ z, LocalValid q z := by
  refine ⟨fun hp => ?_,localPartition_pos hβ⟩
  by_contra hn
  exact hp.ne' (localPartition_zero_of_infeasible hn β)

def localPMF (hβ : 0 < β) (q : Interface S) (h : ∃ z, LocalValid q z) : PMF (Region S S) :=
  ⟨fun z => ENNReal.ofReal (localWeight β q z / localPartition β q),by
    have hp := localPartition_pos hβ h
    have hs : HasSum (localWeight β q) (localPartition β q) :=
      (summable_localWeight hβ.le q).hasSum
    have hn := hs.div_const (localPartition β q)
    rw [div_self hp.ne'] at hn
    have he : ∑' z, ENNReal.ofReal (localWeight β q z / localPartition β q) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun z => div_nonneg (localWeight_nonneg hβ.le q z) hp.le) hn.summable,
        hn.tsum_eq,ENNReal.ofReal_one]
    exact he ▸ CompleteLattice.summable.hasSum⟩

def emptyRegion (S : Finset Site) : Region S S :=
  (fun _ => ⟨0,Fin.elim0⟩,fun _ => emptyPair)

open scoped Classical in
def localLaw (hβ : 0 < β) (q : Interface S) : ProbabilityMeasure (Region S S) :=
  if h : ∃ z, LocalValid q z then ⟨(localPMF hβ q h).toMeasure,inferInstance⟩
  else ⟨Measure.dirac (emptyRegion S),inferInstance⟩

def localKernel (hβ : 0 < β) (S : Finset Site) : Kernel (Interface S) (Region S S) :=
  Kernel.ofFunOfCountable fun q => (localLaw hβ q).toMeasure

instance (hβ : 0 < β) (S : Finset Site) : IsMarkovKernel (localKernel hβ S) :=
  ⟨fun q => (localLaw hβ q).property⟩

theorem localKernel_singleton (hβ : 0 < β) (q : Interface S) (h : ∃ z, LocalValid q z)
    (z : Region S S) :
    localKernel hβ S q {z} = ENNReal.ofReal (localWeight β q z / localPartition β q) := by
  classical
  have hq : localLaw hβ q = ⟨(localPMF hβ q h).toMeasure,inferInstance⟩ := by
    unfold localLaw
    exact dite_eq_left h
  change (localLaw hβ q).toMeasure {z} = _
  rw [hq]
  exact (localPMF hβ q h).toMeasure_apply_singleton z (measurableSet_singleton z)

theorem localKernel_mass (hβ : 0 < β) (q : Interface S) (h : ∃ z, LocalValid q z)
    (z : Region S S) :
    (localKernel hβ S q).real {z} = localWeight β q z / localPartition β q := by
  rw [measureReal_def,localKernel_singleton hβ q h,ENNReal.toReal_ofReal
    (div_nonneg (localWeight_nonneg hβ.le q z) (localPartition_pos hβ h).le)]

theorem localKernel_pos_iff (hβ : 0 < β) (q : Interface S) (h : ∃ z, LocalValid q z)
    (z : Region S S) : 0 < (localKernel hβ S q).real {z} ↔ LocalValid q z := by
  rw [localKernel_mass hβ q h,div_pos_iff_of_pos_right (localPartition_pos hβ h),
    localWeight_pos_iff hβ]

theorem localKernel_ne_zero_of_valid (hβ : 0 < β) {q : Interface S} {z : Region S S}
    (hz : LocalValid q z) : localKernel hβ S q {z} ≠ 0 :=
  (measureReal_ne_zero_iff (measure_ne_top _ _)).mp
    ((localKernel_pos_iff hβ q ⟨z,hz⟩ z).mpr hz).ne'

/-- This identity also covers infeasible interfaces, where both the
weight and the normalizer vanish. -/
theorem localWeight_eq_kernel (hβ : 0 < β) (q : Interface S) (z : Region S S) :
    localWeight β q z = localPartition β q * (localKernel hβ S q).real {z} := by
  by_cases h : ∃ w, LocalValid q w
  · rw [localKernel_mass hβ q h,mul_div_cancel₀ _ (localPartition_pos hβ h).ne']
  · rw [localWeight_zero_of_infeasible h,localPartition_zero_of_infeasible h,zero_mul]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Label
end
