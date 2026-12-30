module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Pressure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Torque
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Barrier.Mirror
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Pressure.Soft
import Mathlib.Tactic.Positivity

/-! The same hard-pin bound holds for every longitudinal field above the
annular threshold, with a common threshold on compact sets of clusters. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open Critical NonGaussian MeasureTheory Filter Set StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction.WallGate Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh)
open Screen Screen.Positive
open Rigid.Special (primaryLaws)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {F : Set (FieldLaw 2)} {K L k t C d : ℝ}
    {R : ℕ} {a w : Site → ℝ}

private theorem soft (o : ↥(Pressure.volume R)) (hR : 0 < R) (hw : 0 ≤ w) (ha : w ≤ a)
    (ht : 0 ≤ t) (hc : cross (W o) (u R t + v R t + w) (v R t+w) (u R t) ≤ C)
    (hd : 0 ≤ d) (hs : cross (W o) (u R t + v R t + w) (v R t) (u R t) ≤ d) :
    let I := region (Pressure.volume R) (Pressure.inner R)
    let J := region (Pressure.volume R) (Pressure.seam R)
    let A := Pressure.source o a
    Pressure.soft A (I ∪ J) t * (∫ z, A z ∂PhaseDiagram.XY.product ↥(Pressure.volume R)) ≤
      Real.exp (Real.pi/2 * (Real.exp (2*C) * d)) * Pressure.soft A I t * Pressure.soft A J t := by
  dsimp only
  have he : u R t + v R t + w = w + v R t + u R t := by abel
  rw [he,add_comm (v R t) w] at hc
  rw [he] at hs
  rw [soft_both o hR,soft_inner,soft_seam,mul_right_comm _ (Dose.Z _ (a + u R t))]
  have hm :
      Dose.Z (W o) (a+v R t+u R t) * Dose.Z (W o) a ≤
        Real.exp (Real.pi/2 * (Real.exp (2 * cross (W o) (w+v R t+u R t) (w+v R t) (u R t)) *
          cross (W o) (w+v R t+u R t) (v R t) (u R t))) *
          Dose.Z (W o) (a+v R t) * Dose.Z (W o) (a+u R t) := by
    unfold W induced
    rw [Z_graph,Z_graph,Z_graph,Z_graph,cross_eq,transfer_eq]
    exact mixed_reduced (first o) (last o) (W_nonneg R) (values_nonneg hw)
      (show values _ w ≤ values _ a from fun i => ha i.val)
      (values_nonneg (u_nonneg _ ht)) (values_nonneg (v_nonneg _ ht))
  refine hm.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (by positivity)))
    (Positive.Z_pos _ _).le) (Positive.Z_pos _ _).le)
  exact (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc zero_le_two)) hd)

def Strong (ν : ProbabilityMeasure (SpinConfiguration 2)) (k K : ℝ) (R : ℕ) : Prop :=
  ∀ a : Site → ℝ, 0 ≤ a → (∀ x ∈ Pressure.middle R, K / Report.unit ν R ≤ a x) →
    ∀ o : ↥(Pressure.volume R), Pressure.Aligned (Pressure.source o a)
      (region (Pressure.volume R) (Pressure.inner R))
      (region (Pressure.volume R) (Pressure.seam R)) k

theorem Strong.mono (hK : K ≤ L) (h : Strong ν k K R) : Strong ν k L R :=
  fun a ha hm => h a ha fun x hx =>
    (div_le_div_of_nonneg_right hK (Real.sqrt_nonneg _)).trans (hm x hx)

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : F ⊆ primaryLaws ν S p) (hc : IsCompact F) (hk : 1 < k) :
    ∃ K : ℝ, 0 < K ∧ ∃ O : Set (FieldLaw 2), IsOpen O ∧ F ⊆ O ∧ ∃ R₀ : ℕ, ∀ R ≥ R₀,
      law ν S (probeUnit ν S p) (mesh R) ∈ O → Strong ν k K R := by
  obtain ⟨C,_,hc'⟩ := Positive.bound Current.bounded_twist
  let d := Real.log k / (Real.pi/2*Real.exp (2*C))
  have hd : 0 < d := div_pos (Real.log_pos hk) (by positivity)
  have hf : Real.exp (Real.pi/2*(Real.exp (2*C)*d)) = k := by
    rw [← mul_assoc,show Real.pi/2*Real.exp (2*C)*d = Real.log k from
      mul_div_cancel₀ _ (show Real.pi/2*Real.exp (2*C) ≠ 0 by positivity),
      Real.exp_log (zero_lt_one.trans hk)]
  refine spread (G := Strong ν k) hν hS hp Strong.mono hc fun P hP u hr => ?_
  obtain ⟨_,Δ,hs,hq⟩ := hF hP
  obtain ⟨K,_,he⟩ := (Sphere.Barrier.reflected hν hS hp hr hs hq).small hν d hd
  refine ⟨K,?_⟩
  filter_upwards [hr.strict.tendsto_atTop.eventually_gt_atTop 0,
    hr.strict.tendsto_atTop.eventually hc',(Sphere.Barrier.tends_level hr.strict.tendsto_atTop).eventually he]
    with i hi hbound hsmall a ha hm o
  obtain ⟨w,hw,hcross⟩ := hsmall
  have hl : w ≤ a := by
    intro x
    by_cases hx : x ∈ Pressure.middle (u i)
    · exact (hw.2.2 x).trans (hm _ hx)
    exact (hw.2.1 x hx).trans_le (ha x)
  refine Pressure.soft_to_hard (region_disjoint (Pressure.inner_disjoint hi))
    (Pressure.continuous_source o a) fun t ht => ?_
  have h := soft o hi hw.1 hl ht.le (hbound o t ht w hw.1 hw.2.1) hd.le (hcross o t ht)
  dsimp only at h
  rw [hf] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
