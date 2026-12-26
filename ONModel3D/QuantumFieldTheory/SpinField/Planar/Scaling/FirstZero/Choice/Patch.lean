module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict.Defect
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Localize a complex functional on the cone of nonnegative windows.
Its value on the original test is the sum of the patch values. The
triangle inequality then selects a patch before its mass is normalized. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Collision MeasureTheory Metric Set QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open scoped ContDiff Manifold

variable {L : RealTest → ℂ}

private theorem sum_window {I : Type} (p : I → RealTest) (hp : ∀ i, Window (p i))
    (hadd : ∀ f g, Window f → Window g → L (f+g) = L f + L g)
    (hzero : L 0 = 0) (s : Finset I) :
    Window (∑ i ∈ s, p i) ∧ L (∑ i ∈ s, p i) = ∑ i ∈ s, L (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨⟨HasCompactSupport.zero,fun _ => le_rfl⟩,hzero⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,hadd _ _ (hp i) ih.1,ih.2]
    exact ⟨window_add (hp i) ih.1,rfl⟩

theorem choose_patch (hadd : ∀ f g, Window f → Window g → L (f+g) = L f + L g)
    (hsm : ∀ c : ℝ, 0 ≤ c → ∀ f, Window f → L (c • f) = (c : ℂ) * L f)
    {F : RealTest} (hf : Window F) {c ε : ℝ}
    (hc : c * (∫ v, F v) < ‖L F‖) (hε : 0 < ε) :
    ∃ (w : Point 2) (f : RealTest), w ∈ tsupport ⇑F ∧ IsUnitBumpAt f w ε ∧
      c ≤ ‖L f‖ ∧ tsupport ⇑f ⊆ tsupport ⇑F := by
  classical
  have hzero : L 0 = 0 := by simpa using hsm 0 le_rfl F hf
  have hs : IsCompact (tsupport ⇑F) := hf.1
  obtain ⟨t,ht,hfin,hcov⟩ := hs.finite_cover_balls hε
  let I := ↥hfin.toFinset
  let U (i : I) := ball i.val ε
  obtain ⟨φ,hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, Point 2)
    (isClosed_tsupport ⇑F) U (fun _ => isOpen_ball) fun v hv => by
      obtain ⟨w,hw,hvw⟩ := mem_iUnion₂.mp (hcov hv)
      exact mem_iUnion.mpr ⟨⟨w,hfin.mem_toFinset.mpr hw⟩,hvw⟩
  let p (i : I) : RealTest := (hf.1.mul_left (f := ⇑(φ i))).toSchwartzMap
    ((φ i).contMDiff.contDiff.mul (F.smooth ⊤))
  have hp (i : I) (v) : p i v = φ i v * F v := rfl
  have hw (i : I) : Window (p i) :=
    ⟨hf.1.mul_left (f := ⇑(φ i)),fun v => mul_nonneg (φ.nonneg i v) (hf.2 v)⟩
  have hsum : ∑ i, p i = F := by
    apply SchwartzMap.ext
    intro v
    simp only [sum_apply,hp,← Finset.sum_mul]
    by_cases hz : F v = 0
    · rw [hz,mul_zero]
    have h1 := φ.sum_eq_one (subset_tsupport _ hz)
    rw [finsum_eq_sum_of_fintype] at h1
    rw [h1,one_mul]
  have hmass : (∑ i, ∫ v, p i v) = ∫ v, F v := by
    rw [← integral_finsetSum _ (fun i _ => (p i).integrable)]
    simp only [← sum_apply,hsum]
  obtain ⟨i,hi⟩ : ∃ i, c * (∫ v, p i v) < ‖L (p i)‖ := by
    by_contra! he
    have hle := (norm_sum_le Finset.univ (fun i => L (p i))).trans
      (Finset.sum_le_sum fun i _ => he i)
    rw [← (sum_window p hw hadd hzero Finset.univ).2,hsum,← Finset.mul_sum,hmass] at hle
    exact hc.not_ge hle
  have hm : 0 < ∫ v, p i v := by
    by_cases hz : ∀ v, p i v = 0
    · rw [show p i = 0 from SchwartzMap.ext hz] at hi
      simp [hzero] at hi
    obtain ⟨v,hv⟩ := not_forall.mp hz
    exact integral_pos_of_integrable_nonneg_ne_zero (p i).continuous (p i).integrable (hw i).2 hv
  let m := ∫ v, p i v
  refine ⟨i.val,m⁻¹ • p i,ht (hfin.mem_toFinset.mp i.property),⟨?_,?_,?_⟩,?_,?_⟩
  · exact fun v => mul_nonneg (inv_nonneg.mpr hm.le) ((hw i).2 v)
  · simp only [smul_apply,smul_eq_mul,integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · intro v hv
    change m⁻¹ * (φ i v * F v) ≠ 0 at hv
    exact ball_subset_closedBall (hφ i (subset_tsupport _
      (left_ne_zero_of_mul (right_ne_zero_of_mul hv))))
  · rw [hsm _ (inv_nonneg.mpr hm.le) _ (hw i),norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hm.le),← div_eq_inv_mul]
    exact (le_div_iff₀ hm).mpr hi.le
  · apply closure_mono
    intro v hv
    change m⁻¹ * (φ i v * F v) ≠ 0 at hv
    exact right_ne_zero_of_mul (right_ne_zero_of_mul hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
