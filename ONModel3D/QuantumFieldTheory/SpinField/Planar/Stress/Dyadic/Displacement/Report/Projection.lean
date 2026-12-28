module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Projection.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Raw

/-!
# A noisy single-box report suffices for the axial approximation
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)
open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Filter
open Projection

theorem project_sub (X Y : Observable) :
    Fold.project (X-Y) = Fold.project X - Fold.project Y := by
  funext σ
  simp only [Fold.project, Fold.skew, Fold.flip, Fold.average, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  ring

theorem SingleBox.approximation (hs : SingleBox ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Approximation (.axial 0) (Fold.polynomial ν) := by
  intro d hd
  obtain ⟨n,hn⟩ := hs.raw hν ht (pow_pos hd 6)
  refine ⟨n+n, ?_⟩
  filter_upwards [hn,eventually_ge_atTop 1] with r h hr X hX hb
  obtain ⟨Y,hY,he⟩ := h X hX.bounded.1 hX.support hb
  refine ⟨Fold.project Y,project_mem hY,project_test hY,?_⟩
  have hw := wall_test hX (by omega : 0 < 2*r) (by omega)
  have hsup : DependsOn (wall (2*r) X) (box (3*r) : Set Site) :=
    dependsOn_box_mono (by omega) hw.support
  have hf : DependsOn (wall (2*r) X - Y) (box (3*r) : Set Site) := by
    intro σ τ h
    simp only [Pi.sub_apply, hsup h, (Expansion.properties hY).2 h]
  have hp := project_moment (hw.bounded.sub (Expansion.bounded hY)) hf
  rw [project_sub,Fold.project_fixed hw] at hp
  exact hp.trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report
end
