module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Stability
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Orbit.Mesh
import UniqueCFT.Limit.Transport

/-! Only the probe normalization of the critical field has to be
tested. Any other multiplier giving the very same limit is close
in ratio. This yields a vanishing second-order error for each
fixed bounded inner annulus before the prediction is taken. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology BoundedContinuousFunction

def Probe (A : Annulus) (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)
    (Q : FieldLaw 2) : Prop :=
  ∀ a : ℕ → Spacing, Vanishing a →
    Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q) →
    ∀ δ : ℝ, 0 < δ → ∀ᶠ m in atTop, ∀ᶠ i in atTop,
      Gram ν (a i).val⁻¹ 1 (sample ν hS f (a i) (A.inner 1 m)) (Real.sqrt (1+δ)) δ

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {A : Annulus}
    {hS : IsRawField S} {f : RealTest} {a z : ℕ → Spacing}

/-- Weak convergence suffices here because a single bounded
annular observable is fixed throughout this limit. -/
theorem change_limit (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    {I : Type} [TopologicalSpace I] {u : ℕ → I} {r : I}
    (hc : Tendsto u atTop (𝓝 r)) (D : Field 2 → I → Field 2)
    (hd : Continuous (Function.uncurry D)) (hr : ∀ ω, D ω r = ω)
    (F : Test) (Y : ℕ → Observable)
    (hy : ∀ i σ, Y i σ = F (D ((probeUnit ν S f (a i)).val • S (a i) σ) (u i))) :
    Tendsto (fun i => ‖vector ν (Y i) - vector ν (sample ν hS f (a i) F)‖)
      atTop (𝓝 0) := by
  let M := (2 * ‖F‖)^2
  let T := fun (ω : Field 2) (c : I) => (F (D ω c) - F ω)^2
  have ht : Continuous (Function.uncurry T) :=
    ((F.continuous.comp hd).sub (F.continuous.comp continuous_fst)).pow 2
  let G : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun x => min M (max 0 x))
    (continuous_const.min (continuous_const.max continuous_id)) M fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min (sq_nonneg _) (le_max_left _ _))]
      exact min_le_left _ _
  have he (ω : Field 2) (c : I) : G (T ω c) = T ω c := by
    change min M (max 0 (T ω c)) = _
    rw [max_eq_right (sq_nonneg _)]
    apply min_eq_right
    unfold M
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [← Real.norm_eq_abs,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (F.norm_coe_le_norm _) (F.norm_coe_le_norm _))
  have hm := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (UniqueCFT.tendsto_map_joint (T := T) hl hc ht) G
  have hi (P : FieldLaw 2) (c : I) :
      (∫ x, G x ∂(P.map fun ω => T ω c).toMeasure) = ∫ ω, T ω c ∂P.toMeasure := by
    have h : Continuous (fun ω => T ω c) := ht.comp (continuous_id.prodMk continuous_const)
    rw [ProbabilityMeasure.toMeasure_map,integral_map h.aemeasurable
      G.continuous.aestronglyMeasurable]
    simp only [he]
  have hzero : (∫ ω, T ω r ∂Q.toMeasure) = 0 := by simp [T,hr]
  simp only [hi,hzero] at hm
  have hr' : Tendsto (fun i => ‖vector ν (Y i) -
      vector ν (sample ν hS f (a i) F)‖^2) atTop (𝓝 0) := by
    refine hm.congr fun i => ?_
    have h : Continuous (fun ω => T ω (u i)) := ht.comp (continuous_id.prodMk continuous_const)
    rw [law,ProbabilityMeasure.toMeasure_map,integral_map
      ((lattice_scaled hS (probeUnit ν S f)) (a i)).1.aemeasurable
      h.aestronglyMeasurable,vector,vector,← map_sub,← real_inner_self_eq_norm_sq,
      ContinuousMap.inner_toLp]
    simp only [starRingEnd_apply,star_trivial,ContinuousMap.sub_apply]
    apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    change T ((probeUnit ν S f (a i)).val • S (a i) σ) (u i) =
      (Y i σ - sample ν hS f (a i) F σ) * (Y i σ - sample ν hS f (a i) F σ)
    rw [hy]
    unfold T
    rw [sq]
    rfl
  simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hr'.sqrt

theorem multiplier_limit (hS : IsRawField S)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q))
    (hc : Tendsto (fun i => (z i).val / (probeUnit ν S f (a i)).val) atTop (𝓝 1)) (F : Test) :
    Tendsto (fun i => ‖vector ν (observe hS (a i) (z i) F) -
      vector ν (sample ν hS f (a i) F)‖) atTop (𝓝 0) := by
  refine change_limit hS hl hc (fun ω c => c • ω) (continuous_snd.smul continuous_fst)
    (fun ω => one_smul ℝ ω) F (fun i => observe hS (a i) (z i) F) ?_
  intro i σ
  rw [smul_smul,div_mul_cancel₀ _ (probeUnit ν S f (a i)).property.ne']
  rfl

theorem normalized (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S (fun _ => z i) (a i)) atTop (𝓝 Q)) :
    Tendsto (fun i => law ν S (probeUnit ν S f) (a i)) atTop (𝓝 Q) ∧
      Tendsto (fun i => (z i).val / (probeUnit ν S f (a i)).val) atTop (𝓝 1) := by
  have hu := Equator.Orbit.deviation_eq_one hν hS hf hQ
  have hn := Equator.Orbit.normalize_limit hν hS hf ha
    (c := fun i => (z i).val / (probeUnit ν S f (a i)).val) hl (zero_lt_one.trans_eq hu.symm)
    (Eventually.of_forall fun i => ⟨div_pos (z i).property (probeUnit ν S f (a i)).property,
      law_change ν hS (probeUnit ν S f) (fun _ => z i) (a i)⟩)
  rw [Equator.Orbit.normalize_eq hu,hu] at hn
  exact hn

theorem Probe.wall (h : Probe A ν hS f Q) (hν : IsFreeBoundaryState betaChi ν)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f) : Wall A ν hS Q := by
  intro a z ha hl ε hε
  have hn := normalized hν hS hf hQ ha hl
  let δ := min (ε/2) ((Real.sqrt (1+ε) - 1)/2)
  have hp : 1 < Real.sqrt (1+ε) := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one
      (show (1:ℝ) < 1+ε by linarith only [hε])
  have hd : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr hp))
  filter_upwards [h a ha hn.1 δ hd] with m hm
  filter_upwards [hm,(multiplier_limit hS hn.1 hn.2 (A.inner 1 m)).eventually
    (gt_mem_nhds hd)] with i hi hc
  exact stable hν hε hd (by linarith only [show δ ≤ ε/2 from min_le_left _ _])
    (by linarith only [show δ ≤ (Real.sqrt (1+ε) - 1)/2 from min_le_right _ _]) hc.le hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single
