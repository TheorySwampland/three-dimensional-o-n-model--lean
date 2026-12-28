module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Cubic

/-! Continuity of discounted Laplace moments. The time integral
realizing a cubic spectral cutoff has one integrable majorant on
the entire family, even as the observation time goes to zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis

open Critical Filter MeasureTheory Set
open Equator.Rigid (line axialSpectrum AxialMeasure)
open Equator.Rigid.Cubic (cost mode discount cost_integrable)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C : ℝ} {σ : Measure ℝ}

private theorem formula {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), cost t * Real.exp (-((t+n)*x))) = mode n x := by
  have hp : 0 < 1+x := by positivity
  have he := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 3 by norm_num) hp
  rw [show (3:ℝ)-1 = 2 by norm_num] at he
  simp only [Real.rpow_ofNat] at he
  rw [mode,discount,← he,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only [cost]
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  congr 2
  ring

theorem transform (h : AxialMeasure σ P) (n : ℕ)
    (hi : IntegrableOn (Equator.Rigid.Cubic.rate n P) (Ioi 0)) :
    Integrable (mode n) σ ∧
      (∫ x, mode n x ∂σ) = ∫ t in Ioi (0:ℝ), Equator.Rigid.Cubic.rate n P t := by
  have := h.sigmaFinite
  let V := volume.restrict (Ioi (0:ℝ))
  let f := fun q : ℝ × ℝ => cost q.1 * Real.exp (-((q.1+n)*q.2))
  have he (t : ℝ) (ht : 0 < t) :
      (∫ x, f (t,x) ∂σ) = Equator.Rigid.Cubic.rate n P t := by
    dsimp only [f,Equator.Rigid.Cubic.rate]
    rw [integral_const_mul]
    exact congrArg (cost t * ·) (h.reads _ (by positivity))
  have hf : Integrable f (V.prod σ) := by
    refine (integrable_prod_iff (by unfold f cost; fun_prop)).mpr ⟨?_,?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (h.damp (t+n) (add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg n))).const_mul (cost t)
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← he _ ht]
    apply integral_congr_ae
    exact ae_of_all _ fun x => (Real.norm_of_nonneg (by unfold f cost; positivity)).symm
  have hm : (fun x => ∫ t, f (t,x) ∂V) =ᵐ[σ] mode n :=
    h.energy.mono fun _ hx => formula hx n
  refine ⟨hf.integral_prod_right.congr hm,?_⟩
  rw [← integral_congr_ae hm,← integral_prod_symm _ hf,integral_prod _ hf]
  exact integral_congr_ae ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => he _ ht)

variable (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)

include hS hg hη hc hC

theorem majorant :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ P ∈ family S, ∀ n : ℕ, ∀ t > (0:ℝ), ‖Equator.Rigid.Cubic.rate n P t‖ ≤ b t := by
  obtain ⟨B,hB,hu⟩ := envelope hS hg hη hc hC
  refine ⟨fun t => B * (Real.exp (-t) + cost t),
    ((integrableOn_exp_neg_Ioi 0).add cost_integrable).const_mul B,?_⟩
  intro P hP n t ht
  obtain ⟨hn,he⟩ := order hS hg hη hc hC hP ht (le_add_of_nonneg_right (Nat.cast_nonneg n))
  dsimp only [Equator.Rigid.Cubic.rate,cost]
  rw [Real.norm_of_nonneg (by positivity)]
  have hh := (mul_le_mul_of_nonneg_left he (sq_nonneg t)).trans (hu P hP t ht)
  linarith only [mul_le_mul_of_nonneg_right hh (Real.exp_pos (-t)).le]

theorem continuous_mode (n : ℕ) :
    (∀ P ∈ family S, Integrable (mode n) (axialSpectrum P)) ∧
    ContinuousOn (fun P => ∫ x, mode n x ∂axialSpectrum P) (family S) := by
  obtain ⟨b,hb,hu⟩ := majorant hS hg hη hc hC
  have hi (P) (hP : P ∈ family S) : IntegrableOn (Equator.Rigid.Cubic.rate n P) (Ioi 0) := by
    have ht : ContinuousOn (line P) (Ioi 0) :=
      ((continuous hS hg hη hc hP).div_const 2).congr fun r hr => by
        dsimp only
        rw [component P hr,mul_div_cancel_left₀ _ two_ne_zero]
    have hd : ContinuousOn (Equator.Rigid.Cubic.rate n P) (Ioi 0) :=
      (show Continuous cost from by unfold cost; fun_prop).continuousOn.mul
        (ht.comp (continuousOn_id.add continuousOn_const)
          (fun _ h => add_pos_of_pos_of_nonneg h (Nat.cast_nonneg n)))
    exact hb.mono' (hd.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hu P hP n _ ht)
  have hm (P) (hP : P ∈ family S) := transform (physical hS hg hη hc hC hP) n (hi P hP)
  have := metrizable_of_compact (hg.compact_family hη hc hS)
  refine ⟨fun P hP => (hm P hP).1,continuousOn_iff_continuous_domRestrict.mpr ?_⟩
  have h : Continuous (fun P : family S => ∫ t in Ioi (0:ℝ), Equator.Rigid.Cubic.rate n P.val t) := by
    refine continuous_of_dominated (F := fun P : family S => Equator.Rigid.Cubic.rate n P.val)
      (fun P => (hi _ P.property).aestronglyMeasurable)
      (fun P => (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => hu _ P.property n _ ht)
      hb ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t+n := add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg n)
    have hr : Continuous (fun Y : family S => profile Y.val (t+n)) := by
      refine continuous_iff_seqContinuous.mpr fun u y hy => ?_
      exact hg.moving_profile hη hc hS (fun i => (u i).property)
        (tendsto_subtype_rng.mp hy) ht' (fun _ => ht') tendsto_const_nhds
    refine continuous_const.mul ((hr.div_const 2).congr ?_)
    intro Y
    rw [component _ ht',mul_div_cancel_left₀ _ two_ne_zero]
  exact h.congr fun Y => (hm _ Y.property).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis
