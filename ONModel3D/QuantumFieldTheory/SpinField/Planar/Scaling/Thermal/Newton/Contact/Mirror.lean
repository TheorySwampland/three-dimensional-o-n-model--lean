module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Row
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Box.Geometry
import all ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face.Reflection

/-! The face estimate applies to an arbitrary reflection-positive,
internally symmetric state. In the moving problem both symmetries
are checked at the temperature of the row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics.CenterPlane
open StatisticalMechanics.PhaseDiagram Filter Critical.Drop
open NonGaussian.Bridge NonGaussian.Bridge.Face NonGaussian.Bridge.Prediction
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 Normal axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Finset Site}
  {k : Fin 3} {t : ℤ}

private theorem reflected_square (hν : Regular ν)
    (hS : ∀ y ∈ S, y k = t) (i : Fin 2) (x : Site) :
    covariance (prediction ν S i x) (signal i x) ν.toMeasure ^ 2 ≤
      covariance (prediction ν S i x) (prediction ν S i x) ν.toMeasure *
      covariance (signal i x) (signal i (axisReflection k (2*t) x)) ν.toMeasure := by
  let n := Normal.axis k
  let u := 2*t
  have hr := hν.reflection
  have hf : IsLocalL2 ν.toMeasure (S : Set Site) (prediction ν S i x) :=
    ⟨(prediction_measurable ν S i x).mono (observed_le _ _) le_rfl,
      prediction_memLp ν S i x,prediction_depends ν S i x⟩
  have hg : IsLocalL2 ν.toMeasure {x} (signal i x) :=
    ⟨(continuous_signal i x).measurable,signal_memLp ν i x,
      fun _ _ h => congrArg (fun s : Spin 2 => s.val i) (h x rfl)⟩
  have hfix (y : Site) (hy : y ∈ S) : n.mirror u y = y := by
    rw [Normal.mirror,show n.ht y = u from congrArg (2 * ·) (hS y hy),sub_self,
      zero_smul,add_zero]
  have hsub : (S : Set Site) ⊆ {z | u ≤ n.ht z} :=
    fun y hy => le_of_eq (congrArg (2 * ·) (hS y hy)).symm
  have he : (fun σ : SpinConfiguration 2 => prediction ν S i x (σ ∘ n.mirror u)) =
      prediction ν S i x := by
    funext σ
    exact hf.dependsOn fun y hy => congrArg σ (hfix y hy)
  have hv : (fun σ : SpinConfiguration 2 => signal i x (σ ∘ n.mirror u)) =
      signal i (axisReflection k (2*t) x) := by
    rw [show n.mirror u = axisReflection k (2*t) from Normal.axis_mirror k u]
    rfl
  rcases le_total (n.ht x) u with hl | hu
  · have hx : Set.MapsTo (n.mirror u) {x} {z | u ≤ n.ht z} := by
      rintro y (rfl : y = x)
      change u ≤ n.ht (n.mirror u y)
      rw [n.ht_mirror]
      omega
    have h := (n.mirror_positive hr u).covariance_sq_le_of_opposite
      (n.mirror_preserving hr u) (n.mirror_involutive u)
      S.finite_toSet hsub (Set.finite_singleton x) hx hf hg
    rwa [he,hv] at h
  · have h := (n.mirror_positive hr u).covariance_sq_le (n.mirror_preserving hr u)
      (n.mirror_involutive u) (Set.finite_singleton x) (Set.singleton_subset_iff.mpr hu)
      S.finite_toSet hsub hg hf
    rwa [he,hv,covariance_comm (signal i x) (prediction ν S i x),mul_comm] at h

/-- The estimate holds on either side of the plane, and on the plane itself. -/
theorem overlap_self_le (hν : Regular ν)
    (hS : ∀ y ∈ S, y k = t) (i : Fin 2) (x : Site) :
    overlap ν S i x x ≤ spinTwoPoint ν (axisReflection k (2*t) x - x) / 2 := by
  have h := reflected_square hν hS i x
  have hr := hν.reflection
  have hs := hν.symmetric
  have hm : (∫ σ, prediction ν S i x σ ∂ν.toMeasure) = 0 :=
    (integral_condExp (observed_le _ _)).trans (signal_mean hs i x)
  have hc (y : Site) : covariance (signal i x) (signal i y) ν.toMeasure =
      spinTwoPoint ν (y-x) / 2 := by
    rw [covariance_eq_sub (signal_memLp ν i x) (signal_memLp ν i y),
      signal_mean hs,zero_mul,sub_zero]
    simpa only [Pi.mul_apply,signal,show ((2 : ℕ+) : ℝ) = 2 by norm_num] using
      hs.coordinate_pair hr.stationary i x y
  have ha : covariance (prediction ν S i x) (signal i x) ν.toMeasure = overlap ν S i x x := by
    rw [covariance_eq_sub (prediction_memLp ν S i x) (signal_memLp ν i x),hm,
      zero_mul,sub_zero,overlap_eq]
    rfl
  have hb : covariance (prediction ν S i x) (prediction ν S i x) ν.toMeasure =
      overlap ν S i x x := by
    rw [covariance_eq_sub (prediction_memLp ν S i x) (prediction_memLp ν S i x),hm,
      zero_mul,sub_zero]
    rfl
  rw [ha,hb,hc,sq] at h
  rcases (overlap_self_nonneg ν S i x).eq_or_lt with hz | hz
  · rw [← hz]
    exact div_nonneg (hν.nonneg _) zero_le_two
  · exact le_of_mul_le_mul_left h hz


theorem overlap_bound (b : Band) {x : Site} {r R : ℕ} (hx : x ∈ box r)
    (hr : 2*r ≤ R) (e : Side) (i : Fin 2) :
    ∀ᶠ N : ℕ in atTop,
      overlap (XY.freeLaw b (box N)) (face 0 R e) i x x ≤ axial (XY.freeState b) R := by
  have hb := in_band b.property
  have hs := free_regular hb
  have he : ∀ z ∈ face 0 R e, z e.1 = level 0 R e := fun _ hz => (face_mem.mp hz).2
  have ht := Face.tendsto_overlap hb.1.le StatisticalMechanics.eventually_subset_box
    (face 0 R e) i x x
  have hd : spinTwoPoint (XY.freeState b) (axisReflection e.1 (2*level 0 R e) x - x) ≤
      axial (XY.freeState b) R := by
    refine (hs.le_axial _ e.1).trans (hs.axial_antitone ?_)
    simpa only [Pi.sub_apply,axisReflection,Function.update_self] using
      (face_gap (o := 0) (x := x) (by simpa only [sub_zero] using hx) hr e).le
  have hl := (overlap_self_le hs he i x).trans (div_le_div_of_nonneg_right hd zero_le_two)
  exact (ht.eventually (gt_mem_nhds (hl.trans_lt (half_lt_self (free_axial_pos hb.1 R))))).mono
    fun _ h => h.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Contact
