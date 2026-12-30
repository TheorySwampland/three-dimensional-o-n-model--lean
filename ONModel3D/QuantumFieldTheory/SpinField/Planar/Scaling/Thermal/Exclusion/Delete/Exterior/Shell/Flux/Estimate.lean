module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux.Sample

/-! An estimate in the centered scalar channel bounds the sum
of the reflected comparisons. -/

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
  obtain ⟨r,L,v,X,Y,hr',hL,hv,hb,hX,hx,hx',hY,hy,hy',herr⟩ := h n ε hε
  obtain ⟨h₁,h₂⟩ := move_ratio hm hr hL hk hb
  let z := Stress.Fixed.Gap.pairing law (polar 2 X) (QFTInfra.LatticeMaximalCorrelation.shift v Y)
  have hv' : |z| ≤ constant q C M * R^(-q) * R^(-(3:ℝ)) := by
    refine (hg r hr' L hL h₁ v hv X hX hx Y hY hy).trans ?_
    have hh := Real.rpow_le_rpow (by positivity) h₂ (by linarith only [hq] : 0 ≤ q)
    refine (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left hh hC.le) hx'
        (Motion.prediction_nonneg hX r) (by positivity))
      hy' (Motion.prediction_nonneg hY.bounded _) (by positivity)).trans_eq ?_
    rw [Real.div_rpow hm.le hr.le,Real.rpow_neg hr.le q]
    unfold constant
    ring
  rw [add_comm _ ε]
  have hh := abs_sub_le (∑ s : Signs, wave Q R (flip s u)) z 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add herr hv')

theorem ReadsPhysical.estimate (h : ReadsPhysical Q R M u) (hg : Bound q C k n)
    (hm : 0 < M) (hq : 1 < q) (hC : 0 < C) (hr : 0 < R) (hk : M*(k:ℝ) ≤ R) :
    |∑ s : Signs, wave Q R (flip s u)| ≤ constant q C M * R^(-q) * R^(-(3:ℝ)) :=
  h.toScalar.estimate hg hm hq hC hr hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
