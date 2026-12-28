module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Motion.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Density
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Rotation.Motion.Bound
import NonzeroQFT.OSJointConvergence

/-! One family of joint distributions for a sequence of spin laws.
A uniform bound on Schwartz tests identifies every ultrafilter limit
from the same mixed moments, without changing the temperatures. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (eq_of_eqOn_realTensors exists_clm_ultrafilter_limit_of_continuous_norm_bound exists_realTensor)
open scoped Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N}

structure Joint (ν : ℕ → ProbabilityMeasure (SpinConfiguration N))
    (a : ℕ → Spacing) (M : MomentFamily N) : Prop where
  rows : ∀ j, NonGaussian.Mesh.Input (ν j)
  vanishing : Vanishing a
  control : ∀ n, ∃ b : Test 2 n → ℝ, Continuous b ∧ b 0 = 0 ∧
    ∀ (j : ℕ) S (l : Fin n → Fin N) f, ‖jointSum (ν j) (a j) S l f‖ ≤ b f
  tendsto : ∀ (n : ℕ) (l : Fin n → Fin N) (f : Test 2 n),
    Tendsto (fun p => jointSum (ν p.1) (a p.1) (box p.2) l f) jointFilter (𝓝 (M n l f))

theorem Joint.full_growth (h : Joint ν a M) (n : ℕ) (l : Fin n → Fin N) (f : Test 2 n) :
    ‖M n l f‖ ≤ growthConstant * (n.factorial : ℝ)^2 * growthSeminorm (n*4) f := by
  refine le_of_tendsto (h.tendsto n l f).norm (Eventually.of_forall fun p => ?_)
  have hi := h.rows p.1
  exact norm_jointSum_le hi.reflected.stationary hi.positive hi.pressure _ _ l f

theorem Joint.growth (h : Joint ν a M) :
    ∃ (s : ℕ) (A γ : ℝ), 0 < s ∧ 0 < A ∧
      ∀ n : ℕ, 0 < n → ∀ (l : Fin n → Fin N) (f : QFTInfra.OsterwalderSchraderAxiom.ZeroTest 2 n),
        ‖M n l f.val‖ ≤ A * (n.factorial : ℝ)^γ * growthSeminorm (n*s) f.val := by
  refine ⟨4,growthConstant,2,by norm_num,growthConstant_pos,fun n _ l f => ?_⟩
  rw [Real.rpow_two]
  exact h.full_growth n l f.val

variable {b : ℕ → Band} {u : ℕ → ℕ} {P : FieldLaw 2}

private theorem tensors (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P)
    {n : ℕ} (l : Fin n → Fin (2 : ℕ+)) (f : Fin n → RealTest) (t : Test 2 n)
    (he : ∀ x, t x = (∏ j, f j (x j) : ℝ)) :
    Tendsto (fun p => jointSum (XY.freeState (b p.1)) (Decay.Flat.mesh (u p.1))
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

private theorem distribution (b : ℕ → Band) (u : ℕ → ℕ)
    (v : Ultrafilter (ℕ × ℕ)) (n : ℕ) (l : Fin n → Fin (2 : ℕ+)) :
    ∃ A : Test 2 n →L[ℂ] ℂ, ∀ f,
      Tendsto (fun p : ℕ × ℕ => jointSum (XY.freeState (b p.1))
        (Decay.Flat.mesh (u p.1)) (box p.2) l f) v (𝓝 (A f)) := by
  obtain ⟨B,hB,hB0,hbound⟩ := uniform_joint n
  obtain ⟨A,hA⟩ := exists_clm_ultrafilter_limit_of_continuous_norm_bound v
    (fun p => jointSum (XY.freeState (b p.1)) (Decay.Flat.mesh (u p.1)) (box p.2) l) hB hB0
    (Eventually.of_forall fun p f => hbound _ _ _ _ f)
  exact ⟨A, fun f => (hA f).1⟩

theorem exists_joint (hu : Tendsto u atTop atTop)
    (hl : HasFieldLimit atTop (fun j => row (b j) (u j)) P) :
    ∃ M, RepresentsMoments P M ∧ Joint (fun j => XY.freeState (b j))
      (fun j => Decay.Flat.mesh (u j)) M := by
  choose M hM using distribution b u (Ultrafilter.of jointFilter)
  have hm : RepresentsMoments P M := by
    intro n l f
    obtain ⟨t,he⟩ := exists_realTensor n f
    exact ⟨(hl.2 n _).1, t, he, tendsto_nhds_unique (hM n l t)
      ((tensors hl l f t he).mono_left (Ultrafilter.of_le _))⟩
  refine ⟨M, hm, fun j => input (b j), Decay.Flat.mesh_vanishing hu, ?_, ?_⟩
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
