module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Argue
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Split

/-! The crossed marks and the pairs of arms are nonnegative at every point. Otherwise a mark concentrated near a point of negative sign contradicts the nonnegative masses of the site argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {a b ψ φ : Point 2 → ℝ} {x y z X : Point 2}

/-- A bump of total mass one at a point, with its support in a small ball. -/
structure Peak (y : Point 2) (ρ : ℝ) (φ : Point 2 → ℝ) : Prop where
  continuous : Continuous φ
  nonneg : 0 ≤ φ
  near : ∀ u, φ u ≠ 0 → ‖u-y‖ < ρ
  integrable : Integrable φ
  mass : ∫ u, φ u = 1

theorem exists_peak (y : Point 2) {ρ : ℝ} (hρ : 0 < ρ) : ∃ φ, Peak y ρ φ := by
  obtain ⟨φ,h₁,h₂,h₃,h₄⟩ := exists_bump y hρ
  have hi : Integrable φ := h₁.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall y ρ)
    fun u hu => by
      by_contra h
      exact hu (mem_closedBall_iff_norm.mpr (h₃ u h).le))
  refine ⟨φ,h₁,h₂,h₃,hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall h₂),ENNReal.ofReal_eq_one] at h₄
  exact h₄

theorem Peak.around {ρ : ℝ} (h : Peak y ρ φ) (h₁ : ‖y‖+ρ ≤ r) (h₂ : δ+ρ ≤ dist y X) : Around r δ X φ :=
  ⟨h.continuous,h.nonneg,fun Y hY => by
    have := norm_le_norm_add_norm_sub' Y y
    linarith only [this,h.near Y hY,h₁],fun Y hY => by
    have h₃ := dist_triangle y Y X
    have h₄ := h.near Y hY
    rw [← dist_eq_norm,dist_comm] at h₄
    linarith only [h₃,h₄,h₂]⟩

theorem Peak.nonzero {ρ : ℝ} (h : Peak y ρ φ) : φ ≠ 0 := fun h₀ => by
  have := h.mass
  simp [h₀] at this

/-- A function which is at most c near a point has at most the mean c there. -/
theorem Peak.le_of {ρ c : ℝ} (h : Peak y ρ φ) {f : Point 2 → ℝ} (hf : Integrable fun u => φ u*f u)
    (hc : ∀ u, ‖u-y‖ < ρ → f u ≤ c) : ∫ u, φ u*f u ≤ c := by
  have h₁ := integral_mono hf (h.integrable.mul_const c) fun u => by
    by_cases hu : φ u = 0
    · simp only [hu,zero_mul,le_refl]
    · exact mul_le_mul_of_nonneg_left (hc u (h.near u hu)) (h.nonneg u)
  rwa [integral_mul_const,h.mass,one_mul] at h₁

variable (W : World ν η U v)
include W

theorem ring_integrable (hψ : Around r δ X ψ) (hδ : 0 < δ) : Integrable fun y => ψ y*ringValue ν U v (y-X) := by
  have hc : Continuous fun y => ψ y*ringValue ν U v (y-X) := by
    refine ContinuousOn.continuous_of_tsupport_subset (s := {y | y ≠ X}) (hψ.continuous.continuousOn.mul
      ((ring_continuous W).comp (continuous_id.sub continuous_const).continuousOn fun y hy => sub_ne_zero.mpr hy))
        (isOpen_ne_fun continuous_id continuous_const) fun y hy => ?_
    have h₁ : tsupport (fun y => ψ y*ringValue ν U v (y-X)) ⊆ {y | δ ≤ dist y X} :=
      closure_minimal (fun y hy => hψ.away y (left_ne_zero_of_mul hy)) (isClosed_le continuous_const (by fun_prop))
    intro h
    have := h₁ hy
    rw [mem_ofPred_eq,h,dist_self] at this
    linarith only [this,hδ]
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun y hy => ?_)
  by_contra h
  exact hy (mem_closedBall_zero_iff.mpr (hψ.inside y (left_ne_zero_of_mul h)))

theorem crossMass_eq (hψ : Around r δ X ψ) (ha : Leg t a) (hb : Leg t b) (hδ : 0 < δ) (hr : r < t) (hX : ‖X‖ ≤ r) :
    (Integrable fun y => ψ y*crossValue ν U v a b X y) ∧
      crossMass ν U v a ψ b X = ∫ y, ψ y*crossValue ν U v a b X y := by
  have h₁ := (full_mixed W hψ ha hb hδ hr hX (x := fun i => Harmonic.Spatial.index (v i) X)
    (Harmonic.Spatial.grid_limit W.joint.grows tendsto_const_nhds)).2
  have h₂ := (ring_integrable W hψ hδ).mul_const (pairing ν (U:Filter ι) v a b)
  have e (y : Point 2) : ψ y*crossValue ν U v a b X y = ψ y*gaze ν U v ![a,b] crossLabels ![X,y] -
      ψ y*ringValue ν U v (y-X)*pairing ν (U:Filter ι) v a b := by rw [crossValue]; ring
  simp only [e]
  refine ⟨h₁.sub h₂,?_⟩
  rw [integral_sub h₁ h₂,integral_mul_const,crossMass]

/-- The crossed mark is nonnegative. -/
theorem cross_nonneg (ha : Leg t a) (hb : Leg t b) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y) :
    0 ≤ crossValue ν U v a b x y := by
  by_contra! hn
  have hm₀ : ((x,y) : Point 2 × Point 2) ∈ {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} := ⟨hx,hy,hxy⟩
  have hc := (continuous_cross W ha hb).continuousAt (two_open.mem_nhds hm₀)
  obtain ⟨ρ₀,hρ₀,hh⟩ := Metric.eventually_nhds_iff.mp (Metric.tendsto_nhds.mp hc _ (half_pos (neg_pos.mpr hn)))
  have hd := dist_pos.mpr hxy
  let r := (t+max ‖x‖ ‖y‖)/2
  have hm : max ‖x‖ ‖y‖ < t := max_lt hx hy
  have hr : r < t := by change (t+max ‖x‖ ‖y‖)/2 < t; linarith only [hm]
  let ρ := min (ρ₀/2) (min ((t-max ‖x‖ ‖y‖)/2) (dist x y/4))
  have hρ : 0 < ρ := lt_min (half_pos hρ₀) (lt_min (by linarith only [hm]) (by linarith only [hd]))
  have ρ₁ : ρ ≤ ρ₀/2 := min_le_left ..
  have ρ₂ : ρ ≤ (t-max ‖x‖ ‖y‖)/2 := (min_le_right ..).trans (min_le_left ..)
  have ρ₃ : ρ ≤ dist x y/4 := (min_le_right ..).trans (min_le_right ..)
  have hxr : ‖x‖+ρ ≤ r := by change _ ≤ (t+max ‖x‖ ‖y‖)/2; linarith only [ρ₂,le_max_left ‖x‖ ‖y‖]
  have hyr : ‖y‖+ρ ≤ r := by change _ ≤ (t+max ‖x‖ ‖y‖)/2; linarith only [ρ₂,le_max_right ‖x‖ ‖y‖]
  obtain ⟨π,hπ⟩ := exists_peak x hρ
  obtain ⟨φ,hφ⟩ := exists_peak y hρ
  have far {X : Point 2} (hX : ‖X-x‖ ≤ ρ) : dist x y/4+ρ ≤ dist y X := by
    have := dist_triangle x X y
    rw [← dist_eq_norm,dist_comm] at hX
    rw [dist_comm y X]
    linarith only [this,hX,ρ₃,hd]
  have hπx (X : Point 2) (hX : π X ≠ 0) : ‖X-x‖ ≤ ρ := (hπ.near X hX).le
  have C : Cast t r (dist x y/4) π ![a,b] fun _ => φ := by
    refine ⟨hr,by positivity,hπ.continuous,hπ.nonneg,hπ.nonzero,fun X hX => ?_,fun p => ?_,fun _ X hX =>
      hφ.around hyr (far (hπx X hX)),?_⟩
    · linarith only [norm_le_norm_add_norm_sub' X x,hπx X hX,hxr]
    · fin_cases p; exacts [ha,hb]
    · obtain ⟨M,L,hB⟩ := (hφ.around (δ := dist x y/4) (X := x) hyr (far (by rw [sub_self,norm_zero]; exact hρ.le))).bump
      exact ⟨M,L,fun _ => hB⟩
  obtain ⟨X,N,hX,hN,_,hM⟩ := argue W C
  have hXρ : ‖X-x‖ ≤ ρ := closure_minimal (s := Function.support π) (t := {X | ‖X-x‖ ≤ ρ}) hπx
    (isClosed_le (by fun_prop) continuous_const) hX
  have hXr : ‖X‖ ≤ r := by linarith only [norm_le_norm_add_norm_sub' X x,hXρ,hxr]
  have hA := hφ.around (δ := dist x y/4) hyr (far hXρ)
  obtain ⟨h₁,h₂⟩ := crossMass_eq W hA ha hb (by positivity) hr hXr
  have h₃ := hN.cross 0 0 1
  rw [hM.cross 0 0 1] at h₃
  change 0 ≤ crossMass ν U v a φ b X/4 at h₃
  rw [h₂] at h₃
  have h₄ := hφ.le_of h₁ (c := crossValue ν U v a b x y/2) fun u hu => by
    have h₅ := hh (y := (X,u)) (by
      rw [Prod.dist_eq]
      refine max_lt ?_ ?_
      · change dist X x < ρ₀
        rw [dist_eq_norm]; linarith only [hXρ,ρ₁,hρ₀]
      · change dist u y < ρ₀
        rw [dist_eq_norm]; linarith only [hu,ρ₁,hρ₀])
    rw [Real.dist_eq] at h₅
    change |crossValue ν U v a b X u-crossValue ν U v a b x y| < _ at h₅
    linarith only [(abs_lt.mp h₅).2]
  linarith only [h₃,h₄,hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
