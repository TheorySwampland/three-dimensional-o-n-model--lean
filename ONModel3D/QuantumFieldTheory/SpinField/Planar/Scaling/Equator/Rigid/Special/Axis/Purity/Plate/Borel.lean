module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Heat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! A vector given by a spin function in a slab above the time zero plane
is, after turning the axes, the wave of a bounded observable in a cube seen
from the plane that touches the cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate

open MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Plane (face)
open Recovery.Plane.Sheet.Mirror.Time (Bounded observe bounded_memLp)
open Equator.Loop.Time.Light.Plane (Whole)
open Equator.Plane.Bridge (Config)
open Selection.Network.Eliminate.Origin.Outside (turn turn_symm_apply)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Mixing
open Thermal.Exclusion.Wall (vacuum)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

/-- The real part of a plane projection in the turned coordinates. -/
theorem carry_condExp {F : Config → ℂ} (hF : Integrable F ν.toMeasure) {w : Whole ν}
    (hw : ⇑w.val =ᵐ[ν.toMeasure] ν.toMeasure[F | face]) :
    ⇑(carry hν w) =ᵐ[vacuum]
      vacuum[fun σ => (F (reindex (turn 0).symm σ)).re | observed 2 (Positive.Transfer.plane 0)] := by
  let G (σ : Config) : ℝ := (F (reindex (turn 0).symm σ)).re
  have hG : Integrable G ν.toMeasure := by
    have hb : MeasurePreserving (reindex (N := 2) (turn 0).symm) ν.toMeasure ν.toMeasure := by
      have h := back_preserving hν
      rwa [← law_eq hν] at h
    exact hb.integrable_comp_of_integrable hF.re
  have h₁ : (fun σ => (w.val σ).re) =ᵐ[ν.toMeasure] ν.toMeasure[G ∘ reindex (turn 0) | face] := by
    refine (hw.fun_comp Complex.re).trans ((Complex.reCLM.comp_condExp_comm (m := face) hF).trans
      (.of_eq ?_))
    congr 1
    funext σ
    change (F σ).re = (F (reindex (turn 0).symm (reindex (turn 0) σ))).re
    congr 2
    funext x
    change σ x = σ (turn 0 ((turn 0).symm x))
    rw [Equiv.apply_symm_apply]
  refine (carry_ae hν w).trans ?_
  filter_upwards [(back_preserving hν).quasiMeasurePreserving.ae (h₁.trans (turned_condExp hν hG))]
    with σ hσ
  refine hσ.trans ?_
  change vacuum[G | observed 2 (Positive.Transfer.plane 0)]
    (reindex (turn 0) (reindex (turn 0).symm σ)) = _
  congr 1
  funext x
  change σ ((turn 0).symm (turn 0 x)) = σ x
  rw [Equiv.symm_apply_apply]

/-- A vector read in a slab of height 2p and width p is a wave of the cube
of radius p at the plane p. -/
theorem Reads.borel {n q p : ℕ} {y : Whole ν} (h : Reads ν n q y) (hn : n ≤ 2*p) (hq : q ≤ p) :
    ∃ X : Stress.Fixed.Observable, IsBoundedObservable X ∧ DependsOn X (box p : Set Site) ∧
      Mixing.borel p X = carry hν y := by
  obtain ⟨F,hm,hb,hd,rfl⟩ := h
  let X (σ : Config) : ℝ := (F (reindex (turn 0).symm (reindex (Positive.Transfer.move p) σ))).re
  have hX : IsBoundedObservable X := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨Complex.measurable_re.comp (hm.comp ?_),C,fun σ => (Complex.abs_re_le_norm _).trans (hC _)⟩
    exact (reindex (N := 2) (turn 0).symm).continuous.measurable.comp
      (reindex (N := 2) (Positive.Transfer.move p)).continuous.measurable
  have hbox : DependsOn X (box p : Set Site) := by
    intro σ τ hs
    refine congrArg Complex.re (hd fun x hx => hs _ ?_)
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hx
    have h₂' := abs_le.mp h₂
    have h₃' := abs_le.mp h₃
    refine (PhaseDiagram.Pressure.box_mem_iff _ _).mpr fun i => ?_
    fin_cases i
    all_goals
      simp [Positive.Transfer.move,turn_symm_apply]
      omega
  refine ⟨X,hX,hbox,Lp.ext ?_⟩
  have hF : MemLp F 2 ν.toMeasure := bounded_memLp ν hm hb
  have hw : ⇑(observe ν F hm hb).val =ᵐ[ν.toMeasure] ν.toMeasure[F | face] :=
    MemLp.condExpL2_ae_eq_condExp (𝕜 := ℂ) Recovery.Plane.face_le hF
  refine (borel_zero hX p).trans ((carry_condExp hν (hF.integrable one_le_two) hw).trans (.of_eq ?_)).symm
  change _ = vacuum[X ∘ reindex (Positive.Transfer.move p).symm | observed 2 (Positive.Transfer.plane 0)]
  congr 1
  funext σ
  change _ = (F (reindex (turn 0).symm
    (reindex (Positive.Transfer.move p) (reindex (Positive.Transfer.move p).symm σ)))).re
  congr 3
  funext x
  change σ x = σ ((Positive.Transfer.move p).symm (Positive.Transfer.move p x))
  rw [Equiv.symm_apply_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate
end
