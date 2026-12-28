module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Mesh
import Mathlib.Analysis.SpecificLimits.Basic

/-! The thermal exponent is intrinsic to a detected magnetic law.
Every sequence of real spacings can be rounded to reciprocal integer
spacings without changing the realized law or any mixed moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Equator.Law (dimension dimension_eq)
open Equator.Orbit (act timeAct_zero)
open Selection.Speed (spacing)
open scoped Topology

/-- On the detected locus the set in this definition is a singleton. -/
def energy (Q : FieldLaw 2) := sInf {e | ∃ Δ, Detected Q Δ e}

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {Δ e : ℝ} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i} {a : ℕ → Spacing}

theorem Detected.energy_eq (h : Detected Q Δ e) : energy Q = e := by
  have he : {t | ∃ d, Detected Q d t} = ({e} : Set ℝ) := by
    ext t
    exact ⟨fun ⟨_,ht⟩ => (ht.unique h).2,by rintro rfl; exact ⟨_,h⟩⟩
  rw [energy,he,csInf_singleton]

theorem Recovers.exponents (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : Detected Q (dimension f Q) (energy Q) := by
  obtain ⟨Δ,e,hd⟩ := h.detected hν hf hQ
  rwa [hd.energy_eq,dimension_eq hν hS hf hQ (h.scales hν hf hQ hd)]

/-- No extraction is made when the real mesh is rounded. -/
theorem rounded_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q)) :
    HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f)
      (reciprocal (meshRadius (a i)) (meshRadius_pos _))) Q := by
  let n i := meshRadius (a i)
  let r (i : ℕ) : Spacing := ⟨(n i : ℝ)⁻¹ / (a i).val,
    div_pos (inv_pos.mpr (Nat.cast_pos.mpr (meshRadius_pos _))) (a i).property⟩
  have hr : Tendsto r atTop (𝓝 (spacing 0)) := by
    have hd : Tendsto (fun j => (a j).val⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨ha, Eventually.of_forall fun j => (a j).property⟩)
    have ht := (tendsto_nat_floor_div_atTop.comp hd).inv₀ one_ne_zero
    rw [inv_one] at ht
    apply tendsto_subtype_rng.mpr
    simp only [spacing,neg_zero,Real.exp_zero]
    refine ht.congr' ?_
    filter_upwards [ha.eventually_le_const zero_lt_one] with j hj
    change ((⌊(a j).val⁻¹⌋₊ : ℝ) / (a j).val⁻¹)⁻¹ =
      (meshRadius (a j) : ℝ)⁻¹ / (a j).val
    rw [meshRadius_eq_floor hj,inv_div,div_eq_mul_inv,div_eq_mul_inv,mul_comm]
  have ht := Equator.Orbit.moving_limit hν hS hf ha hl hr
  rw [show act f (spacing 0) Q = Q from timeAct_zero hν hS hf ⟨a, ha, hl⟩] at ht
  have he (i : ℕ) : Dilation.mesh (r i) (a i) = reciprocal (meshRadius (a i)) (meshRadius_pos _) :=
    Subtype.ext (div_mul_cancel₀ _ (a i).property.ne')
  simpa only [he] using ht

theorem Recovers.thermal_scale (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hu : Tendsto u atTop atTop)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q) :
    Unit.Scale ν u (energy Q) := by
  have ha : Vanishing (fun i => reciprocal (u i) (hup i)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hu)
  have hd := h.exponents hν hf ⟨_,ha,hc.1⟩
  intro r hr
  refine tendsto_of_subseq_tendsto fun v hv => ?_
  obtain ⟨w,hw,hm⟩ := strictMono_subseq_of_tendsto_atTop (hu.comp hv)
  have ht : HasFieldLimit atTop (fun i => law ν S (probeUnit ν S f)
      (reciprocal (u (v (w i))) (hup (v (w i))))) Q :=
    ⟨hc.1.comp (hv.comp hw.tendsto_atTop),fun n g => ⟨(hc.2 n g).1,fun _ => (hc.2 n g).2.1 _,
      (hc.2 n g).2.2.comp (hv.comp hw.tendsto_atTop)⟩⟩
  exact ⟨w,h.scale hν hf hm ht hd r hr⟩

theorem Recovers.energy_limit (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q)) :
    Tendsto (fun i => -Real.log (Unit.doubling ν (meshRadius (a i))) / Real.log 2)
      atTop (𝓝 (energy Q)) := by
  have hscale := h.thermal_scale hν hf (meshRadius_tendsto ha) (rounded_limit hν hS hf ha hl)
  have hd : Tendsto (fun i => Unit.doubling ν (meshRadius (a i))) atTop
      (𝓝 (2 ^ (-energy Q))) := by
    refine (hscale 2 zero_lt_two).congr fun i => ?_
    simp only [Unit.doubling,← Nat.cast_two (R := ℝ),← Nat.cast_mul,
      Nat.floor_natCast]
  have ht := (hd.log (Real.rpow_pos_of_pos zero_lt_two _).ne').neg.div_const (Real.log 2)
  rw [Real.log_rpow zero_lt_two,neg_mul,neg_neg,
    mul_div_cancel_right₀ _ (Real.log_pos one_lt_two).ne'] at ht
  exact ht

theorem Recovers.continuousOn_energy (h : Recovers ν hS f) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) : ContinuousOn energy (clusterLaws ν S f) := by
  have ht := Equator.Orbit.continuousOn_of_moving hν hS hf (F := fun _ => energy)
    (fun _ a => -Real.log (Unit.doubling ν (meshRadius a)) / Real.log 2)
    (fun ha hl _ => h.energy_limit hν hf ha hl)
  have hc : Continuous (fun Q : FieldLaw 2 => (spacing 0,Q)) :=
    continuous_const.prodMk continuous_id
  exact ht.comp hc.continuousOn (fun _ hQ => ⟨Set.mem_univ _,hQ⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
