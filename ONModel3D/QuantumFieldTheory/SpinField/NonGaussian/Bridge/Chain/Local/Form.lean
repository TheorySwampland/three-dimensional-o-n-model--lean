module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Value

/-! The form of one mark at every point near the origin. The inequality of the site argument holds at points arbitrarily close to a given one, and it passes to the limit by continuity and by the lower semicontinuity of the two arms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open scoped Topology ENNReal
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {a b ψ : Point 2 → ℝ} {x y z X : Point 2}

theorem field_A (hx : ‖x‖ < t) : (limitField ν U v t).A b x = gaze ν U v (fun _ : Unit => b) armLabel fun _ => x := by
  dsimp only [limitField]
  exact indicator_of_mem (s := {x : Point 2 | ‖x‖ < t}) hx _

theorem field_J (hx : ‖x‖ < t) : (limitField ν U v t).J a b x = legsValue ν U v a b x/2 := by
  dsimp only [limitField]
  exact indicator_of_mem (s := {x : Point 2 | ‖x‖ < t}) hx _

theorem field_w (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y) :
    (limitField ν U v t).w b x y = gaze ν U v (fun _ : Unit => b) armLabels ![x,y]/2 := by
  dsimp only [limitField]
  exact indicator_of_mem (s := {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}) (a := (x,y)) ⟨hx,hy,hxy⟩ _

theorem field_n (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y) :
    (limitField ν U v t).n a b x y = crossValue ν U v a b x y/4 := by
  dsimp only [limitField]
  exact indicator_of_mem (s := {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}) (a := (x,y)) ⟨hx,hy,hxy⟩ _

theorem field_s (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hz : ‖z‖ < t) (h₁ : x ≠ y) (h₂ : x ≠ z) (h₃ : y ≠ z) :
    (limitField ν U v t).s a b x y z = bothValue ν U v a b x y z/16 := by
  dsimp only [limitField]
  exact indicator_of_mem (s := {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧
    p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}) (a := (x,y,z)) ⟨hx,hy,hz,h₁,h₂,h₃⟩ _

theorem field_s_diag : (limitField ν U v t).s a b x y y = 0 := by
  dsimp only [limitField]
  exact indicator_of_notMem (s := {p : Point 2 × Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧
    p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}) (a := (x,y,y)) (fun h => h.2.2.2.2.2 rfl) _

/-- An integral of a nonnegative reading as a mass. -/
theorem mass_integral {f : Point 2 → ℝ} (hψ : 0 ≤ ψ) (hf : ∀ y, ψ y ≠ 0 → 0 ≤ f y) (hi : Integrable fun y => ψ y*f y) :
    mass ψ f = ENNReal.ofReal (∫ y, ψ y*f y) := by
  have hn (y : Point 2) : 0 ≤ ψ y*f y := by
    by_cases hy : ψ y = 0
    · rw [hy,zero_mul]
    · exact mul_nonneg (hψ y) (hf y hy)
  rw [ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn)]
  exact lintegral_congr fun y => (ENNReal.ofReal_mul (hψ y)).symm

theorem double_product {χ : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ} (hψ : Continuous ψ) (hχ : Continuous χ)
    (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) : double ψ χ H =
      ∫⁻ p : Point 2 × Point 2, ENNReal.ofReal (ψ p.1)*(ENNReal.ofReal (χ p.2)*ENNReal.ofReal (H p.1 p.2)) ∂volume.prod volume := by
  have hm : Measurable fun p : Point 2 × Point 2 =>
      ENNReal.ofReal (ψ p.1)*(ENNReal.ofReal (χ p.2)*ENNReal.ofReal (H p.1 p.2)) :=
    (hψ.measurable.comp measurable_fst).ennreal_ofReal.mul
      ((hχ.measurable.comp measurable_snd).ennreal_ofReal.mul hH.ennreal_ofReal)
  rw [lintegral_prod _ hm.aemeasurable]
  exact lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

/-- The integral of a continuous reading against a mark depends continuously on the site. -/
theorem window_limit {F : Point 2 → Point 2 → ℝ} (hF : ContinuousOn (fun p : Point 2 × Point 2 => F p.1 p.2)
      {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}) (hψ : Around r δ x ψ) (hr : r < t) (hδ : 0 < δ) (hx : ‖x‖ < t)
    {X : ℕ → Point 2} (hX : Tendsto X atTop (𝓝 x)) :
    (Integrable fun y => ψ y*F x y) ∧ Tendsto (fun k => ∫ y, ψ y*F (X k) y) atTop (𝓝 (∫ y, ψ y*F x y)) := by
  let s := (t+‖x‖)/2
  have hs : s < t := by change (t+‖x‖)/2 < t; linarith only [hx]
  have hs' : ‖x‖ < s := by change ‖x‖ < (t+‖x‖)/2; linarith only [hx]
  let C : Set (Point 2 × Point 2) := (Metric.closedBall 0 s ∩ Metric.closedBall x (δ/2)) ×ˢ
    (Metric.closedBall 0 r ∩ {y | δ ≤ dist y x})
  have hC : IsCompact C := ((isCompact_closedBall _ _).inter (isCompact_closedBall _ _)).prod
    ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const (by fun_prop)))
  have hin : C ⊆ {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} := fun p hp => by
    have h₁ := mem_closedBall_zero_iff.mp hp.1.1
    have h₂ := Metric.mem_closedBall.mp hp.1.2
    have h₃ := mem_closedBall_zero_iff.mp hp.2.1
    have h₄ : δ ≤ dist p.2 x := hp.2.2
    refine ⟨h₁.trans_lt hs,h₃.trans_lt hr,fun h => ?_⟩
    rw [h] at h₂
    linarith only [h₂,h₄,hδ]
  obtain ⟨M,hM⟩ := hC.exists_bound_of_continuousOn (hF.mono hin)
  have hi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψ.compact
  have mem {Y y : Point 2} (hY : Y ∈ Metric.closedBall (0:Point 2) s ∩ Metric.closedBall x (δ/2)) (hy : ψ y ≠ 0) :
      (Y,y) ∈ C := ⟨hY,mem_closedBall_zero_iff.mpr (hψ.inside y hy),hψ.away y hy⟩
  have hx₀ : x ∈ Metric.closedBall (0:Point 2) s ∩ Metric.closedBall x (δ/2) :=
    ⟨mem_closedBall_zero_iff.mpr hs'.le,Metric.mem_closedBall_self (half_pos hδ).le⟩
  have hc {Y : Point 2} (hY : Y ∈ Metric.closedBall (0:Point 2) s ∩ Metric.closedBall x (δ/2)) :
      Continuous fun y => ψ y*F Y y := by
    have hD : IsClosed (Metric.closedBall (0:Point 2) r ∩ {y | δ ≤ dist y x}) :=
      Metric.isClosed_closedBall.inter (isClosed_le continuous_const (by fun_prop))
    refine ContinuousOn.continuous_of_tsupport_subset (s := {y | ‖y‖ < t ∧ Y ≠ y}) (hψ.continuous.continuousOn.mul
      (hF.comp (by fun_prop : Continuous fun y : Point 2 => (Y,y)).continuousOn fun y hy =>
        ⟨(mem_closedBall_zero_iff.mp hY.1).trans_lt hs,hy⟩)) ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_ne_fun continuous_const continuous_id)) ?_
    refine (closure_minimal (fun y hy => ?_ : Function.support _ ⊆ Metric.closedBall (0:Point 2) r ∩ {y | δ ≤ dist y x}) hD).trans
      fun y hy => (hin (⟨hY,hy⟩ : (Y,y) ∈ C)).2
    exact (mem hY (left_ne_zero_of_mul hy)).2
  have hb {Y : Point 2} (hY : Y ∈ Metric.closedBall (0:Point 2) s ∩ Metric.closedBall x (δ/2)) (y : Point 2) :
      ‖ψ y*F Y y‖ ≤ ψ y*M := by
    by_cases hy : ψ y = 0
    · rw [hy,zero_mul,zero_mul,norm_zero]
    · rw [norm_mul,Real.norm_of_nonneg (hψ.nonneg y)]
      exact mul_le_mul_of_nonneg_left (hM _ (mem hY hy)) (hψ.nonneg y)
  refine ⟨(hi.mul_const M).mono' (hc hx₀).aestronglyMeasurable (.of_forall (hb hx₀)),?_⟩
  have hev : ∀ᶠ k in atTop, X k ∈ Metric.closedBall (0:Point 2) s ∩ Metric.closedBall x (δ/2) := by
    filter_upwards [hX.norm.eventually (gt_mem_nhds hs'),hX (Metric.closedBall_mem_nhds x (half_pos hδ))] with k h₁ h₂
    exact ⟨mem_closedBall_zero_iff.mpr h₁.le,h₂⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun y => ψ y*M) (hev.mono fun k hk =>
    (hc hk).aestronglyMeasurable) (hev.mono fun k hk => .of_forall (hb hk)) (hi.mul_const M) (.of_forall fun y => ?_)
  by_cases hy : ψ y = 0
  · simp only [hy,zero_mul]
    exact tendsto_const_nhds
  have ho : IsOpen {p : Point 2 × Point 2 | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2} := two_open
  have := (hF.continuousAt (ho.mem_nhds (hin (mem hx₀ hy)))).tendsto.comp
    ((hX.prodMk_nhds (tendsto_const_nhds (x := y))))
  exact this.const_mul (ψ y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
