module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Sample

/-! Add the reflected comparisons before taking absolute values.
The exact character identity then places the microscopic pairing in
the centered scalar channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable IsCylinderProbe IsScalarProbe Observable
  prediction internalAverage internalAverage_dependsOn dependsOn_box_mono)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Infinity
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Classical Topology ContDiff
open Critical
open Stress (Tensor)
open Stress.Fixed (contraction)
open Stress.Fixed.Gap.Visitor (pulse unitShell compact_unitShell)
open Stress.Fixed.Shell.Visitor (physical physical_local)

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}
variable {Q : Point 2 → Tensor} {u : Point 2}

def constant (q C M : ℝ) := C * M^q * M * M

theorem Reads.estimate (h : Reads Q R M u) (hg : Bound q C k n)
    (hm : 0 < M) (hq : 1 < q) (hC : 0 < C) (hr : 0 < R) (hk : M*(k:ℝ) ≤ R) :
    |∑ s : Signs, wave Q R (flip s u)| ≤ constant q C M * R^(-q) * R^(-(3:ℝ)) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hs : 0 < (Fintype.card Signs:ℝ) := by positivity
  obtain ⟨r,L,v,X,Δ,B,z,b,w,hr',hL,hw,hv,hb,hX,hx,hx',hy,he⟩ :=
    h n _ (div_pos hε hs)
  obtain ⟨h₁,h₂⟩ := move_ratio hm hr hL hk hb
  let Y := physical Δ B z b w (Stress.strain (pulse 2) u)
  have hY : IsScalarProbe Y := physical_scalar ..
  have H := hg r hr' L hL h₁ v hv X hX hx Y hY
    (dependsOn_box_mono hw (physical_local ..))
  have hv' : |∑ s : Signs, sample X v Δ B z b w u s| ≤
      constant q C M * R^(-q) * R^(-(3:ℝ)) := by
    refine (congrArg abs (polar_physical free_at_chi hX Δ B z b w 2 v u).symm).trans_le
      (H.trans ?_)
    have hh := Real.rpow_le_rpow (by positivity) h₂ (by linarith only [hq] : 0 ≤ q)
    refine (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hh hC.le) hx'
        (Motion.prediction_nonneg hX r) (by positivity))
      hy (Motion.prediction_nonneg hY.bounded _) (by positivity)).trans_eq ?_
    rw [Real.div_rpow hm.le hr.le,Real.rpow_neg hr.le q]
    unfold constant
    ring
  have herr : |(∑ s : Signs, wave Q R (flip s u)) - (∑ s : Signs, sample X v Δ B z b w u s)| ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun s _ => he s).trans_eq ?_)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hs.ne']
  rw [add_comm _ ε]
  have hh := abs_sub_le (∑ s : Signs, wave Q R (flip s u))
    (∑ s : Signs, sample X v Δ B z b w u s) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add herr hv')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
