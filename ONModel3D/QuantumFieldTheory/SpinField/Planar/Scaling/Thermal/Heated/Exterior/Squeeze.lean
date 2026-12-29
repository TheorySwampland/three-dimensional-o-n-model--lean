module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior.Agreement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive

/-! Identification at a prescribed dose. Use a generic smaller dose
on the first mesh and on a slight contraction of the second mesh.
Ferromagnetic order gives the two inequalities on the original
lattice. Only spatial continuity is used to remove the contraction. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior

open Critical Collision Heat Filter NonGaussian QFTInfra.Foundation
open NonGaussian.Bridge.Arm (readCharge)
open Reheat.Reconstruction (ends)
open StatisticalMechanics.PhaseDiagram
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    {u v w : ℕ → ℕ} {P Q R V : FieldLaw 2} {k : ℕ} {t q r Δ e : ℝ}
    {X : Config 2 (k+k)}

private theorem order {α β : ℝ} (hα : 0 < α) (hab : α ≤ β) (z : XY.Charge Site) :
    readCharge (XY.freeState α) z ≤ readCharge (XY.freeState β) z := by
  have hm := Lattice.monotone z (β := β) (d := 1)
    (sub_nonneg.mpr hab) zero_le_one (by linarith only [hα])
  rwa [mul_one,sub_sub_cancel] at hm

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hb : Bond.Recovers ν hS p) (ht : 0 < t)
    (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (h' : HeatedLimit ν S p (Unit.T ν) t v Q R)
    (hi : Function.Injective X)

include hν hS hp hb ht h hi

theorem smaller {j : ℕ → ℕ} (hj : StrictMono j) (hq : 0 < q) (hqt : q < t)
    (hg : HeatedLimit ν S p (Unit.T ν) q (u ∘ j) Q V) :
    Sign.cosine P (ends k) X ≤ Sign.cosine V (ends k) X := by
  have hT := hb.tendsto_T hν hp
  have hβ := (Reheat.eventually_band hT ht.le h.strict.tendsto_atTop).mono fun _ hz =>
    Length.in_band hz
  have hβ' := (Reheat.eventually_band hT hq.le hg.strict.tendsto_atTop).mono fun _ hz =>
    Length.in_band hz
  have hu := hj.tendsto_atTop
  have hf := (Sign.grid hν hS hp (vanishing_reciprocal h.strict h.pos) hβ h.heated
    (ends k) hi).comp hu
  have hf' := Sign.grid hν hS hp (vanishing_reciprocal hg.strict hg.pos) hβ' hg.heated (ends k) hi
  refine le_of_tendsto_of_tendsto hf hf' ?_
  filter_upwards [hu.eventually hβ] with i hi'
  have he : temperature betaChi (Unit.T ν) (u (j i)) t ≤
      temperature betaChi (Unit.T ν) (u (j i)) q :=
    sub_le_sub_left (div_le_div_of_nonneg_right hqt.le (Unit.T_pos hν (h.pos _)).le) _
  exact mul_le_mul_of_nonneg_left (order hi'.1 he _)
    (pow_nonneg (probeUnit ν S p (reciprocal (u (j i)) (h.pos _))).property.le _)

omit h in
theorem contracted {l : ℕ → ℕ} (hl : StrictMono l) (hq : 0 < q)
    (h' : HeatedLimit ν S p (Unit.T ν) t v Q R)
    (hg : HeatedLimit ν S p (Unit.T ν) q (w ∘ l) Q V)
    (hw : ∀ i, 0 < w i) (hw' : Tendsto w atTop atTop) (hr : 0 < r)
    (hwv : Tendsto (fun i => (w i : ℝ) / v i) atTop (𝓝 r))
    (hd : Bond.Detected Q Δ e) (hs : t * r ^ (3-e) < q) :
    Sign.cosine V (ends k) X ≤ r ^ (Δ*(k+k:ℕ)) * Sign.cosine R (ends k) (r • X) := by
  have hT := hb.tendsto_T hν hp
  obtain ⟨_,hb',_,hT'⟩ := hb.moving_units hν hp h'.strict h'.critical hd hr hw hwv
  let a i := reciprocal (w i) (hw i)
  let x i := Collision.cell (a i) ∘ X
  have ha : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hw')
  have hx : Tendsto (fun i => Stress.position (a i) ∘ x i) atTop (𝓝 X) :=
    Equator.Magnetic.rounded_limit ha tendsto_const_nhds
  have hβ := (Reheat.eventually_band hT hq.le hg.strict.tendsto_atTop).mono fun _ hz =>
    Length.in_band hz
  have hu := hl.tendsto_atTop
  have hf := Sign.grid hν hS hp (vanishing_reciprocal hg.strict hg.pos) hβ hg.heated (ends k) hi
  have hf' := (Origin.scale hν hS hp h' hT ht.le hr hwv hw hb' (ends k) hi (x := x) hx).comp hu
  refine le_of_tendsto_of_tendsto hf hf' ?_
  filter_upwards [hβ,hu.eventually ((hT'.const_mul t).eventually_le_const hs)] with i hi' hj
  have he : temperature betaChi (Unit.T ν) (w (l i)) q ≤
      temperature betaChi (Unit.T ν) (v (l i)) t := by
    rw [temperature,temperature,sub_le_sub_iff_left,div_le_div_iff₀ (Unit.T_pos hν (h'.pos _))
      (Unit.T_pos hν (hw _))]
    rw [← mul_div_assoc,div_le_iff₀ (Unit.T_pos hν (h'.pos _))] at hj
    exact hj
  exact mul_le_mul_of_nonneg_left (order hi'.1 he _)
    (pow_nonneg (probeUnit ν S p (a (l i))).property.le _)

include h'

theorem Jets.le (ha : Dose.OneArm ν) (hx : ∀ j, ‖X j‖ < 1)
    (hj : Jets ν S p (Unit.T ν) Q X) :
    Sign.cosine P (ends k) X ≤ Sign.cosine R (ends k) X := by
  obtain ⟨Δ,e,hd,_⟩ := hb.joint hν hp h.strict h.critical
  have he : 0 < 3-e := by
    have hh := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith only [hh]
  have hT := hb.tendsto_T hν hp
  have hc := Sign.cosine_continuousAt hν hS hp h' hT ht.le (ends k) hi
  have hc' : ContinuousAt (Sign.cosine R (ends k)) ((1:ℝ) • X) := by rwa [one_smul]
  have hf : Tendsto (fun s : ℝ => s ^ (Δ*(k+k:ℕ)) * Sign.cosine R (ends k) (s • X))
      (𝓝 1) (𝓝 (1 ^ (Δ*(k+k:ℕ)) * Sign.cosine R (ends k) ((1:ℝ) • X))) :=
    (Real.continuousAt_rpow_const 1 _ (.inl one_ne_zero)).tendsto.mul
      (hc'.tendsto.comp (tendsto_id.smul_const X))
  rw [Real.one_rpow,one_smul,one_mul] at hf
  refine ge_of_tendsto (hf.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))) ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
  obtain ⟨w,hwp,hw,hwv⟩ := rescaled_integer h'.strict.tendsto_atTop hr.1
  have hwc := (hb.moving_units hν hp h'.strict h'.critical hd hr.1 hwp hwv).1
  have hs := mul_lt_of_lt_one_right ht (Real.rpow_lt_one hr.1.le hr.2 he)
  obtain ⟨q,hq,j,l,A,B,hj',hl,hA,hB,heq⟩ :=
    hj.between hν hS hp hT ha hi hx h.strict.tendsto_atTop hw h.pos hwp h.critical hwc
      (mul_nonneg ht.le (Real.rpow_nonneg hr.1.le _)) hs
  have hq₀ := (mul_pos ht (Real.rpow_pos_of_pos hr.1 _)).trans hq.1
  exact ((smaller hν hS hp hb ht h hi hj' hq₀ hq.2 hA).trans_eq heq).trans
    (contracted hν hS hp hb ht hi hl hq₀ h' hB hwp hw hr.1 hwv hd hq.1)

theorem Jets.same (ha : Dose.OneArm ν) (hx : ∀ j, ‖X j‖ < 1)
    (hj : Jets ν S p (Unit.T ν) Q X) :
    Sign.cosine P (ends k) X = Sign.cosine R (ends k) X :=
  (hj.le hν hS hp hb ht h h' hi ha hx).antisymm (hj.le hν hS hp hb ht h' h hi ha hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Exterior
