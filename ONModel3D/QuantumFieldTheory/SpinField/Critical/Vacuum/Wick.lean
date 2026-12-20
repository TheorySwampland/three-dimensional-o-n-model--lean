module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum.Recovery
import OSReconstruction.Adapter.Wightman
import IsingI.Boundary

/-! The mixed continuation agrees on the physical tube with the
original spectral kernel. The same boundary values hold in every
forward direction. Ordered compact recovery therefore suffices for
the full joint Wick relation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTInfra.OsterwalderSchraderAxiom
open Filter QFTInfra.WickRotationReconstruction QFTInfra.WightmanAxiom
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open scoped Topology ComplexConjugate

variable {N : ℕ+} {k : ℕ} {D : Reduced N}

variable {M : MomentFamily N}

theorem Coherent.analytic_eqOn_tube (h : Coherent D) (l : Fin (k+1) → Fin N) :
    Set.EqOn (analyticKernel D l) (D.kernel (k+1) l) (Tube.forwardTube 2 (k+1)) := by
  rw [tube_eq]
  intro z hz
  have hred := ((BHW.mem_forwardTube_iff_basepoint_and_reducedDiff z).mp
    (by simpa only [BHW_forwardTube_eq] using hz)).2
  exact (h.analytic_eq_of_reduced_mem l hred).trans
    ((D.data k l).wickPairKernel_eqOn_forwardTube hz).symm

theorem Coherent.analytic_boundary (h : Coherent D) (l : Fin (k+1) → Fin N) :
    HasBoundaryValue (analyticKernel D l) (D.full (k+1) l) := by
  intro f η hη
  apply (D.boundary (k+1) l f η hη).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply integral_congr_ae
  filter_upwards with x
  rw [h.analytic_eqOn_tube l (IsingI.approach_mem_forwardTube hη hε x)]

theorem wick_of_ordered (hos : IsOSMultiplet M) (he : D.OrderedRecovery M) :
    IsJointWickPair M D.full := by
  have h := coherent_of_ordered hos he
  refine joint_wick_of_entries ?_
    (fun n l => ⟨D.kernel n l,D.holomorphic n l,D.growth n l,D.boundary n l⟩)
  intro n l
  cases n with
  | zero =>
    refine ⟨D.kernel 0 l,D.holomorphic 0 l,D.boundary 0 l,?_⟩
    intro f
    have hvol : (volume : Measure (Config 2 0)) = Measure.dirac 0 :=
      Measure.volume_pi_eq_dirac (x := 0)
    simp only [hos.normalized,hvol,integral_dirac,Reduced.kernel,one_mul]
  | succ k =>
    exact ⟨analyticKernel D l,(D.holomorphic _ l).congr (h.analytic_eqOn_tube l),
      h.analytic_boundary l,realSection_recovers hos he l⟩

theorem ordered_iff_wick (hos : IsOSMultiplet M) :
    D.OrderedRecovery M ↔ IsJointWickPair M D.full :=
  ⟨wick_of_ordered hos,D.ordered_of_wick⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
