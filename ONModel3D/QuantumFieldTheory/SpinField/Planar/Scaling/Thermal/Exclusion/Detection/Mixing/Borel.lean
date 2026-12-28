module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Heat

/-! A bounded Borel probe on any lattice has an actual vector on the
observed plane. Its Gibbs mirror norm is the norm of this vector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Stress.Fixed (Observable)
open CenterPlane (observed measurable_observed)
open Stiffness.Markov (given reindex reindex_symm integral_mirror_sq condExp_reindex)
open Positive.Transfer (plane atPlane preserving)
open Positive.Cross (Space wave backward)
open scoped Classical InnerProductSpace

variable {X : Observable} {p r : ℕ}

theorem bounded_square (h : IsBoundedObservable X) : MemLp X 2 vacuum := by
  obtain ⟨C,hC⟩ := h.2
  exact MemLp.of_bound h.1.aestronglyMeasurable C (.of_forall fun σ =>
    (Real.norm_eq_abs _).trans_le (hC σ))

def borel (p : ℕ) (X : Observable) : Space :=
  if h : IsBoundedObservable X then
    (((bounded_square h).condExp (m := observed 2 (plane p)) one_le_two).comp_measurePreserving
      (backward p)).toLp _
  else 0

theorem borel_wave (p : ℕ) (Y : Wall.Observable) : borel p Y = wave p Y := by
  rw [borel,dite_eq_left (IsBoundedObservable.of_continuous Y.continuous)]
  rfl

theorem borel_ae (h : IsBoundedObservable X) (p : ℕ) :
    ⇑(borel p X) =ᵐ[vacuum] (given Positive.Transfer.law (plane p) X)
      ∘ (reindex (Positive.Transfer.move p).symm) := by
  rw [borel,dite_eq_left h]
  exact MemLp.coeFn_toLp _

theorem borel_zero (h : IsBoundedObservable X) (p : ℕ) :
    ⇑(borel p X) =ᵐ[vacuum] given Positive.Transfer.law (plane 0)
      (X ∘ reindex (Positive.Transfer.move p).symm) := by
  have he (x : Site) : (Positive.Transfer.move p).symm x ∈ plane 0 ↔ x ∈ plane p := by
    change (Positive.Transfer.move p).symm x 2 = (↑(0:ℕ) : ℤ) ↔ x 2 = (p:ℤ)
    simp [Positive.Transfer.move]
    omega
  exact (borel_ae h p).trans
    (condExp_reindex _ (backward p) he (h.integrable Positive.Transfer.law)).symm

theorem borel_norm (h : IsBoundedObservable X) (hx : DependsOn X (box r : Set Site))
    (hp : r ≤ p) :
    ‖borel p X‖ = Stress.Fixed.Shell.mirror (XY.freeState betaChi) X p := by
  have hs : DependsOn X (Stiffness.Markov.lower 2 (p:ℤ)) :=
    hx.mono fun _ he => (((Pressure.box_mem_iff _ _).mp he 2).2).trans (Int.ofNat_le.mpr hp)
  have ht := integral_mirror_sq NonGaussian.Threshold.betaChi_pos Positive.Transfer.phase
    (bounded_square h) (measurable_observed h.1 hs).stronglyMeasurable
  have hb : atPlane p (borel p X) =ᵐ[vacuum] given Positive.Transfer.law (plane p) X := by
    filter_upwards [(preserving p).quasiMeasurePreserving.ae (borel_ae h p)] with σ hσ
    exact hσ.trans (congrArg (given Positive.Transfer.law (plane p) X) (reindex_symm _ σ))
  rw [← Real.sqrt_sq (norm_nonneg _),Stress.Fixed.Shell.mirror]
  apply congrArg Real.sqrt
  refine Eq.trans ?_ (ht.symm.trans (integral_congr_ae (.of_forall fun _ => mul_comm ..)))
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,← sq]
  rw [← Positive.Transfer.square_move p (borel p X)]
  exact integral_congr_ae (hb.mono fun _ he => congrArg (·^2) he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
