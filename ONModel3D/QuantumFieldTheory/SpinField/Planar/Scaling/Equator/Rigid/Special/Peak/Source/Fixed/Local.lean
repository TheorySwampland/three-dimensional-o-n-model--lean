module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Fixed.Circle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Comparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover continuity of the true physical integrand from the
centered representation on each local patch. The uncovered
regions are disjoint from the whole active annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed

open Real Set Metric
open Motion
open Final.Raw (Tile Patch)
open QFTInfra.Foundation (Point)

variable {t s u h K A B : ℝ} {x y : Point 2}

open Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame cut cut_one cut_mem cut_smooth cut_compact cut_zero)
open scoped Topology

variable {F : Frame} {w : Window} {n ε b C : ℝ}
variable {f : Point 2 → ℝ}

theorem local_continuous (hc : 0 < A)
    (hf : Continuous (fun v : Point 2 => cut (1/32) v * f (x+A • v))) :
    ContinuousAt f x := by
  let g := fun y : Point 2 => A⁻¹ • (y-x)
  have hg : Continuous g := by unfold g; fun_prop
  have he : ‖g x‖ < 1/32 := by simp [g]
  refine (hf.comp hg).continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [hg.norm.continuousAt.eventually (gt_mem_nhds he)] with y hy
  rw [Function.comp_apply,cut_one (by norm_num) hy.le,one_mul]
  simp only [g,smul_inv_smul₀ hc.ne',add_comm x,sub_add_cancel]

theorem on_circle (hK : 1 ≤ K) (hc : 0 < A)
    (hs : ∀ x, f x ≠ 0 → ‖x‖ ∈ Icc (2*K⁻¹) (K/2))
    (hf : ∀ x, ‖x‖ ∈ Icc K⁻¹ K →
      Continuous (fun v : Point 2 => cut (1/32) v * f (x+A • v))) :
    Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : ‖x‖ ∈ Icc K⁻¹ K
  · exact local_continuous hc (hf _ hx)
  have he : ∀ᶠ y in 𝓝 x, ‖y‖ ∉ Icc K⁻¹ K :=
    continuous_norm.continuousAt.eventually (isClosed_Icc.isOpen_compl.mem_nhds hx)
  refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq ?_
  filter_upwards [he] with y hy
  by_contra hn
  obtain ⟨ha,hb⟩ := hs y hn
  exact hy ⟨by linarith only [ha,norm_nonneg y],by linarith only [hb,hK]⟩

theorem section_continuous (e : Ready F w) {P : Tile}
    (hp : Patch P B) (hε : 0 < ε) (H : WindowBound n) (he : P.h ≤ H.δ)
    (hD : P.AmplitudeBound (fun x => Cap.window n (atPoint P.s x)) C) :
    Continuous (fun v : Point 2 => cut (1/32) v * value F w P.t P.s ε n P.h P.u (P.source v)) := by
  obtain ⟨L,_,hl⟩ := Patch.regular
  have h := hl hp
  obtain ⟨R,hr⟩ := Tile.assembly e.free e.smooth e.scalar e.cutoff hp.curve hε
    (fun i => (hD i).1)
  change Continuous (fun v : Point 2 => cut (1/32) v *
    Final.Raw.reading F w P.t P.s P.u ε P.h (fun x => Cap.window n (atPoint P.s x)) (P.source v))
  simp only [hr.pair h (clear H he)]
  exact continuous_finsetSum _ fun i _ => (hr.smooth i).continuous.clm_apply h.vector_continuous

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Fixed
end
