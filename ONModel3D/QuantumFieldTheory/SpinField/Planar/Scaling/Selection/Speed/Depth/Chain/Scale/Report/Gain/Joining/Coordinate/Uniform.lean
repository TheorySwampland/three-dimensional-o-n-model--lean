module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate.Normalized
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Pointwise convergence of the finite matrix suffices for one
uniform inverse bound and convergence of the fixed-support seeds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate

open Filter Finset MeasureTheory Critical Stress Reference
open Critical.Interaction (Kernel)
open Spherical (Data Hall)
open Network.Flow (radial)
open Stress.Insertion.Radial (Band UnitRadius flow flow_mul flow_symm band_lower)
open Meet.Reading (Hilbert)
open Recovery.Letter (Word)
open scoped Classical Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ p B b t : ℝ}
    {W : Submodule ℝ (Hall K Δ)}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Carrier.Balance (FixedOn fixed_expand)
open Carrier.Spin (carryWord)
open Spectrum (Base Admitted)
open Packet.Scene (word expand_word)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m n N : ℕ} {q : Letters A} {L : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {x : Base β L q} {V : Hilbert q}

open scoped Ring
open Carrier.Contact (Words Follows)
open Joining.Lifting (Frame)
open Speed.Depth.Radial.Magnetic.Actual.Pin (regular)

namespace Panel

variable [FiniteDimensional ℝ F] (w : Panel β F N) (x : Base β L q)
    (M : Hilbert q →ₗ[ℝ] F) {H : ℝ} (D : F ≃ₗ[ℝ] F)

variable {ι : Type} {l : Filter ι} {p₁ : ι → Letters A} (y : ∀ i, Base β L (p₁ i))
    (R : ∀ i, Hilbert (p₁ i) →ₗ[ℝ] F) (S : ι → F ≃ₗ[ℝ] F)

theorem regular_limit [l.NeBot]
    (ht : ∀ z, Tendsto (fun i => R i (w.seed (y i) z)) l (𝓝 z)) :
    Tendsto (fun i => w.back (y i) (R i)) l (𝓝 1) ∧
      ∀ᶠ i in l, w.Right (y i) (R i) (‖(1 : F →L[ℝ] F)‖ + 1) := by
  let := FiniteDimensional.completeSpace ℝ F
  obtain ⟨e,he,hb,hr⟩ := regular (A := fun i => w.response (y i) (R i))
    (f := fun z => z) ht (fun _ h => h)
  have hu : e.symm.toContinuousLinearMap = 1 := by
    refine ContinuousLinearMap.ext fun z => ?_
    exact (he (e.symm z)).symm.trans (e.apply_symm_apply z)
  rw [hu] at hb
  refine ⟨hb,?_⟩
  filter_upwards [hr,hb.norm.eventually (gt_mem_nhds
    (lt_add_one ‖(1 : F →L[ℝ] F)‖))] with i hi hn
  exact ⟨hi,le_of_lt hn⟩

theorem seed_limit (hp : Words l p₁ q)
    (hb : Tendsto (fun i => w.back (y i) (R i)) l (𝓝 1))
    (he : ∀ z, M (w.seed x z) = z) (z : F) :
    Follows l p₁ q (fun i => (w.frame (y i) (R i) (S i)).seed z) ((w.frame x M D).seed z) := by
  have hz : Tendsto (fun i => w.back (y i) (R i) z) l (𝓝 z) :=
    (show Continuous (fun f : F →L[ℝ] F => f z) from continuous_id.clm_apply
      continuous_const).continuousAt.tendsto.comp hb
  have hw := (w.value.continuous_of_finiteDimensional.tendsto _).comp hz
  rw [w.frame_center x M D he,w.seed_eq]
  simp_rw [frame_apply,seed_eq]
  exact Passage.centered_limit hp (tendsto_pi_nhds.mp hw)

end Panel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Coordinate
end
