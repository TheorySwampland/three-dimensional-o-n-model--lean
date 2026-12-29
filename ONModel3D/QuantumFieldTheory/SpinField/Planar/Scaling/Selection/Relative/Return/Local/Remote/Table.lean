module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Exponent

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Hole.Norm
import Mathlib.Tactic.FieldSimp

/-! A finite exterior table is averaged in the actual normalized field law.
Its pairing with an interior table goes through one physical annulus whose
radial flow suppresses every component above the chosen energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet.Reading Stress
open Letter.Packet.Field
open Letter.Packet.Field.Annulus (Local Prediction Fades)
open Letter.Packet.Field.Hole (exterior_value)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Stress.Insertion.Radial (Band UnitRadius)
open scoped Classical ENNReal RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ B : ℝ} {m n D : ℕ} (v : Model Q Δ m A)

omit [Nonempty A] in
private theorem value_norm {q : Letters A} {W : Reader A} {T : Finset Site}
    (hdraw : W.sensor.draw (normalizedLaw Q) = q) (g : (↥T → A) → ℝ) :
    lpNorm (Low.value W T g) 2 (normalizedLaw Q).toMeasure ≤
      ‖(Hilbert.tests q).expand T g‖ := by
  let μ := (normalizedLaw Q).toMeasure
  let Z := Low.value W T g
  have hm : Measurable Z := Finset.measurable_sum _ fun x _ =>
    measurable_const.mul (Image.weight_measurable W T x)
  have hi (x : ↥T → A) : Integrable (fun ω => probability W T x ω * ‖g x‖^(2:ℝ)) μ :=
    Image.weighted_integrable (Image.weight_measurable W T x) (Image.weight_bounds W T x)
      (integrable_const _)
  have hI : (∫ ω, ‖Z ω‖^(2:ℝ) ∂μ) ≤ ∑ x, entries q T x * ‖g x‖^(2:ℝ) := by
    calc
      _ ≤ ∫ ω, ∑ x, probability W T x ω * ‖g x‖^(2:ℝ) ∂μ := by
        refine integral_mono_of_nonneg (.of_forall fun ω => Real.rpow_nonneg (norm_nonneg _) _)
          (integrable_finsetSum _ fun x _ => hi x) (.of_forall fun ω => ?_)
        exact Hole.finite_jensen (fun x => probability W T x ω) g (by norm_num)
          (fun x => (Image.weight_bounds W T x ω).1) (Image.weight_total W T ω)
      _ = _ := by
        rw [integral_finsetSum _ (fun x _ => hi x)]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [integral_mul_const,← hdraw,Sensor.draw_entries]
        rfl
  rw [Lp.norm_def,toReal_eLpNorm,lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by simp) hm.aestronglyMeasurable,lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2:ℝ≥0∞) ≠ 0)
    (by simp) (Lp.memLp _).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat]
  rw [Hole.table_integral (q := q) g]
  exact Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _)
    hI (by norm_num)

theorem remote_table (hB : 0 ≤ B) (hD : 16*(n+1) ≤ D)
    (f : (↥(box n) → A) → ℝ)
    (hf : (v.cylinder f).read v.system ∈ (Band (magneticExtension (normalizedKernel Q)) Δ B)ᗮ)
    {T : Finset Site} (hT : Disjoint (box D) T) (g : (↥T → A) → ℝ) :
    |⟪(Hilbert.tests v.q).expand (box n) f,(Hilbert.tests v.q).expand T g⟫| ≤
      (16*((n:ℝ)+1))^B * (D:ℝ)^(-B) *
        ‖(Hilbert.tests v.q).expand (box n) f‖ * ‖(Hilbert.tests v.q).expand T g‖ := by
  have hDn : 16*((n:ℝ)+1) ≤ (D:ℝ) := by exact_mod_cast hD
  have h16 : (16:ℝ) ≤ D := by linarith only [hDn,Nat.cast_nonneg (α := ℝ) n]
  have hDp : 0 < (D:ℝ) := (by norm_num : (0:ℝ) < 16).trans_le h16
  let μ := (normalizedLaw Q).toMeasure
  let R : Spacing := ⟨(D:ℝ)/4,show 0 < (D:ℝ)/4 from div_pos hDp (by norm_num)⟩
  let t : Spacing := ⟨16*((n:ℝ)+1)/(D:ℝ),show 0 < 16*((n:ℝ)+1)/(D:ℝ) by positivity⟩
  let Z := Low.value v.W T g
  let F := (Hilbert.tests v.q).expand (box n) f
  let G := (Hilbert.tests v.q).expand T g
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one hDp).mpr hDn⟩
  have hr : (Model.ball n).val = R.val/2*t.val := by
    change 2*((n:ℝ)+1) = ((D:ℝ)/4)/2*(16*((n:ℝ)+1)/(D:ℝ))
    field_simp
    ring
  have hR : (Model.ball n).val ≤ R.val/2 := by
    rw [hr]
    exact mul_le_of_le_one_right (by positivity) ht.2
  have hnD : n ≤ D := by omega
  have hST : Disjoint (box n) T := Finset.disjoint_left.mpr fun j hj hjT =>
    Finset.disjoint_left.mp hT (mem_box_norm.mpr ((mem_box_norm.mp hj).trans
      (by exact_mod_cast hnD))) hjT
  obtain ⟨hz,hbz⟩ := exterior_value v h16 (fun j hj => by
    have hjD : (D:ℝ) < ‖j‖ :=
      lt_of_not_ge fun he => Finset.disjoint_left.mp hT (mem_box_norm.mpr he) hj
    exact (half_le_self hDp.le).trans hjD.le) g
  obtain ⟨Y,hy⟩ := (v.cylinder f).predict (normalizedLaw Q) hR
  have hfade : Fades v.system (v.cylinder f) B := by
    intro u hu
    exact (Multiple.Expansion.orthogonal_decay v.system.geometry.conformal
      v.system.geometry.bounded hB hu hf).trans
      (mul_le_mul_of_nonneg_left ((v.cylinder f).read_norm v.system)
        (Real.rpow_nonneg hu.1.le _))
  have hY : lpNorm Y 2 μ ≤ t.val^B * ‖F‖ := by
    refine (hy.flow_bound (v.cylinder f) v.system hr ht.2).trans ((hfade _ ht).trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg t.property.le _)
    simpa only [Nat.cast_ofNat,← Lp.norm_def,← toReal_eLpNorm] using
      mean_norm v.actual.draw (p := 2) (by decide) n f
  have hZ : lpNorm Z 2 μ ≤ ‖G‖ := value_norm v.actual.draw g
  obtain ⟨C,hC⟩ := hbz
  have hzm : MemLp Z 2 μ :=
    MemLp.of_bound (hz.mono (Recovery.Strong.Magnetic.info_le _) le_rfl).aestronglyMeasurable C
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hC ω))
  have hym := hy.local.mem (normalizedLaw Q) 2
  have hinner : ⟪hym.toLp Y,hzm.toLp Z⟫ = ∫ ω, Y ω * Z ω ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hym.coeFn_toLp,hzm.coeFn_toLp] with ω h₁ h₂
    rw [h₁,h₂,Real.inner_apply,mul_comm]
  change |⟪F,G⟫| ≤ _
  rw [Plane.separated_table v.actual.draw hST f g]
  change |∫ ω, mean v.W n f ω * Z ω ∂μ| ≤ _
  rw [← hy.remote (v.cylinder f) (v.separated R) Z hz ⟨C,hC⟩,← hinner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp,Lp.norm_toLp,toReal_eLpNorm,toReal_eLpNorm]
  refine (mul_le_mul hY hZ lpNorm_nonneg (mul_nonneg (Real.rpow_nonneg t.property.le _) (norm_nonneg _))).trans_eq ?_
  rw [show t.val = 16*((n:ℝ)+1)/(D:ℝ) from rfl,Real.div_rpow (by positivity) hDp.le,
    div_eq_mul_inv,Real.rpow_neg hDp.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
