module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Growth
import NonzeroQFT.OSJointConvergence
import NonzeroQFT.OSEnvelope

/-! Extension from tensor products to arbitrary joint tests at all
vanishing spacings. The outer sequence of spacings is the one used
for the field limit. There is no dyadic rounding. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram QFTInfra.Foundation
open Length (Band input)
open Length.Newton.Reconstruction (Joint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (eq_of_eqOn_realTensors exists_clm_ultrafilter_limit_of_continuous_norm_bound
    exists_realTensor growthSeminorm_le_schwartzSeminorm)
open scoped Topology

private theorem uniform_joint (n : ℕ) :
    ∃ b : Test 2 n → ℝ, Continuous b ∧ b 0 = 0 ∧
      ∀ (β : Band) (j : Spacing) S (l : Fin n → Fin (2 : ℕ+)) f,
        ‖jointSum (XY.freeState β) j S l f‖ ≤ b f := by
  let p := n * 4
  let q : Seminorm ℂ (Test 2 n) :=
    (Finset.Iic (p,p)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2)
  let C := Real.sqrt (1 + (n : ℝ) * ((2 : ℕ) + (1 : ℝ))) ^ p
  have hq : Continuous q :=
    (schwartz_withSeminorms ℂ (Config 2 n) ℂ).continuous_finsetSup_seminorm _
  refine ⟨fun f => growthConstant * (n.factorial : ℝ)^2 * (C * (2^p * q f)),
    ((hq.const_mul _).const_mul _).const_mul _, by simp, ?_⟩
  intro β j S l f
  have h := input β
  exact (norm_jointSum_le h.reflected.stationary h.positive h.pressure _ _ l f).trans
    (mul_le_mul_of_nonneg_left (growthSeminorm_le_schwartzSeminorm p f)
      (mul_nonneg growthConstant_pos.le (sq_nonneg _)))

private theorem tensor_limit (β : Band) (j : Spacing) {n : ℕ}
    (l : Fin n → Fin (2 : ℕ+)) (f : Fin n → RealTest) (t : Test 2 n)
    (he : ∀ x, t x = (∏ i, f i (x i) : ℝ)) :
    Tendsto (fun S => jointSum (XY.freeState β) j S l t) atTop
      (𝓝 (mixedMoment (sample β j) (fun i => componentTest (l i) (f i)) : ℂ)) := by
  have hF := isLatticeField (N := 2) (varianceUnit _ (input β).positive.twoPoint_nonneg)
  rw [sample,weight, hF.mixedMoment_map]
  simp_rw [jointSum_tensor _ _ _ l f t he]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_cutoff_product hF _ l f)

variable {b : ℕ → Band} {u : ℕ → Spacing} {P : FieldLaw 2}

private theorem tensors (hl : HasFieldLimit atTop (fun j => sample (b j) (u j)) P)
    {n : ℕ} (l : Fin n → Fin (2 : ℕ+)) (f : Fin n → RealTest) (t : Test 2 n)
    (he : ∀ x, t x = (∏ j, f j (x j) : ℝ)) :
    Tendsto (fun p => jointSum (XY.freeState (b p.1)) (u p.1)
      (box p.2) l t) jointFilter
      (𝓝 (mixedMoment P (fun j => componentTest (l j) (f j)) : ℂ)) := by
  have ht := (hl.2 n (fun j => componentTest (l j) (f j))).2.2
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  refine tendsto_iff_forall_eventually_mem.mpr fun U hU => ?_
  obtain ⟨V,hVU,hV,hopen⟩ := mem_nhds_iff.mp hU
  rw [jointFilter, eventually_curry_iff]
  filter_upwards [hlim (hV.mem_nhds hopen)] with k hk
  have hinner := (tensor_limit (b k) (u k) l f t he).comp box_tendsto
  filter_upwards [hinner (hV.mem_nhds hk)] with r hS
  exact hVU hS

private theorem distribution (b : ℕ → Band) (u : ℕ → Spacing)
    (v : Ultrafilter (ℕ × ℕ)) (n : ℕ) (l : Fin n → Fin (2 : ℕ+)) :
    ∃ A : Test 2 n →L[ℂ] ℂ, ∀ f,
      Tendsto (fun p : ℕ × ℕ => jointSum (XY.freeState (b p.1))
        (u p.1) (box p.2) l f) v (𝓝 (A f)) := by
  obtain ⟨B,hB,hB0,hbound⟩ := uniform_joint n
  obtain ⟨A,hA⟩ := exists_clm_ultrafilter_limit_of_continuous_norm_bound v
    (fun p => jointSum (XY.freeState (b p.1)) (u p.1) (box p.2) l) hB hB0
    (Eventually.of_forall fun p f => hbound _ _ _ _ f)
  exact ⟨A, fun f => (hA f).1⟩

theorem exists_joint (hu : Vanishing u)
    (hl : HasFieldLimit atTop (fun j => sample (b j) (u j)) P) :
    ∃ M, RepresentsMoments P M ∧ Joint (fun j => XY.freeState (b j))
      (u) M := by
  choose M hM using distribution b u (Ultrafilter.of jointFilter)
  have hm : RepresentsMoments P M := by
    intro n l f
    obtain ⟨t,he⟩ := exists_realTensor n f
    exact ⟨(hl.2 n _).1, t, he, tendsto_nhds_unique (hM n l t)
      ((tensors hl l f t he).mono_left (Ultrafilter.of_le _))⟩
  refine ⟨M, hm, fun j => input (b j), hu, ?_, ?_⟩
  · intro n
    obtain ⟨B,hB,hB0,hbound⟩ := uniform_joint n
    exact ⟨B,hB,hB0,fun j => hbound (b j) (u j)⟩
  · intro n l f
    refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
    intro v hv
    obtain ⟨A,hA⟩ := distribution b u v n l
    have heq : A = M n l := by
      apply eq_of_eqOn_realTensors jointTensorDensity
      intro g t h
      rw [hm.tensor l g t h]
      exact tendsto_nhds_unique (hA t) ((tensors hl l g t h).mono_left hv)
    rw [← heq]
    exact hA f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
