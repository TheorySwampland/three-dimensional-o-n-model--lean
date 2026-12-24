module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local.Close
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Base

/-! The reading with two separated marks between two distant legs in a free box converges to the integral of the crossed mark of the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Bridge (freeGraph)
open Bridge.Chain.Site (weigh)
open Bridge.Chain.Lattice (inside legUnit markUnit legUnit_pos markUnit_pos)
open Bridge.Chain.Local (World Leg Spread Far crossSum cross_limits limitField mass double crossValue Around cross_mass cross_mass_nonneg)
open Harmonic (Limit.Joint)
open Harmonic.Spatial (point)
open Qualification (amplitude amplitude_pos)
open Height.Wave (Space)
open State
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ} {n : ℕ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ} {a b φ ψ : Space → ℝ}


/-- A free box around the origin with full radii. -/
def crate (Λ : Finset Site) (a : ↥Λ) : Arrival := ⟨Λ,0,a,1⟩

theorem through_walk {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] (g : Bridge.Graph I E) (c x y d : I) :
    through g 1 c x y d = ENNReal.ofReal (Site.walk g [(x,c),(x,y),(y,d)]) := by
  have h := (Site.run_below g [(x,c),(x,y),(y,d)]).top ENNReal.one_ne_top
  rw [Site.walk,Site.nu,ENNReal.ofReal_toReal h,through]
  have hm : Measurable (act (bare g x y) (act (bare g y d) (Z g))) := measurable_act _ (measurable_act _ (measurable_Z g))
  rw [Site.bare_flip g c x hm]
  rfl

/-- The reading of a free box as a sum over all paths. -/
theorem read_cross (hν : IsFreeBoundaryState betaChi ν) {Λ : Finset Site} (o : ↥Λ) (n : ℕ) (ha : ∀ x, 0 ≤ a x) (hφ : ∀ x, 0 ≤ φ x)
    (hψ : ∀ x, 0 ≤ ψ x) (hb : ∀ x, 0 ≤ b x) : (medium hν n (full (crate Λ o)) (full_nonneg _)).read
      ((medium hν n (full (crate Λ o)) (full_nonneg _)).spot a) [φ,ψ] b =
        ENNReal.ofReal (crossSum Λ ν n (flatten φ) (flatten a) (flatten ψ) (flatten b)) := by
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  let W (c x y d : ↥Λ) : ℝ := Site.walk (freeGraph betaChi_pos.le Λ) [(x,c),(x,y),(y,d)]
  have h := quad_real (I := ↥Λ) (A := fun c => a (place n 0 c.val)/((((2:ℝ)^n)^3)^2*axial ν (2^n)))
    (Φ := fun c => φ (place n 0 c.val)/(((2:ℝ)^n)^3*amplitude ν (2^n))) (Ψ := fun c => ψ (place n 0 c.val)/(((2:ℝ)^n)^3*amplitude ν (2^n)))
    (B := fun c => b (place n 0 c.val)) (F := W)
    (fun c => div_nonneg (ha _) (by positivity)) (fun c => div_nonneg (hφ _) (by positivity)) (fun c => div_nonneg (hψ _) (by positivity))
    (fun c => hb _) fun c x y d => Site.walk_nonneg ..
  have e : crossSum Λ ν n (flatten φ) (flatten a) (flatten ψ) (flatten b) = ∑ c : ↥Λ, a (place n 0 c.val)/((((2:ℝ)^n)^3)^2*axial ν (2^n))*
      ∑ x : ↥Λ, φ (place n 0 x.val)/(((2:ℝ)^n)^3*amplitude ν (2^n))*∑ y : ↥Λ, ψ (place n 0 y.val)/(((2:ℝ)^n)^3*amplitude ν (2^n))*
        ∑ d : ↥Λ, b (place n 0 d.val)*W c x y d := by
    have hs : legUnit ν n*legUnit ν n = (((2:ℝ)^n)^3)^2*axial ν (2^n) := by
      rw [legUnit]
      have := Real.mul_self_sqrt hA.le
      linear_combination ((((2:ℝ)^n)^3)^2)*this
    have hl := legUnit_pos hν n
    simp only [crossSum,weigh,inside,Lattice.leg,Lattice.mark,flatten,← Full.place_point,← hs]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
    change _ = a (place n 0 c.val)/(legUnit ν n*legUnit ν n)*(φ (place n 0 x.val)/markUnit ν n*(ψ (place n 0 y.val)/markUnit ν n*(b (place n 0 d.val)*W c x y d)))
    simp only [W]
    field_simp
  rw [e,h,read_quad]
  refine le_antisymm (quad_mono fun c x y d => (through_walk _ c x y d).le) (quad_mono fun c x y d => (through_walk _ c x y d).ge)

theorem flatten_spread (hφ : Window φ r) : Spread r (flatten φ) :=
  ⟨flatten_continuous hφ,fun X => hφ.nonneg _,fun X hX => by
    by_contra h
    exact hX (hφ.outside _ ((not_le.mp h).trans_le (flat_le (WithLp.toLp 2 X))))⟩

/-- The double integral of a crossed mark between separated windows. -/
theorem double_cross (W : World ν η 𝒰 v) {π φ a b : Point 2 → ℝ} (hπ : Spread r π) (hφ : Spread r φ) (hf : Far δ π φ) (ha : Leg t a) (hb : Leg t b)
    (hr : r < t) (hδ : 0 < δ) : double π φ ((limitField ν 𝒰 v t).n a b) =
      ENNReal.ofReal (∫ X, π X*((∫ y, φ y*crossValue ν 𝒰 v a b X y)/4)) := by
  have hm (X : Point 2) (hX : π X ≠ 0) := (cross_mass W ha hb (hφ.around hf hX) hr hδ ((hπ.inside X hX).trans_lt hr)).1
  have hn (X : Point 2) (hX : π X ≠ 0) := cross_mass_nonneg W ha hb (hφ.around hf hX) hr hδ ((hπ.inside X hX).trans_lt hr)
  have hi : Integrable fun X => π X*((∫ y, φ y*crossValue ν 𝒰 v a b X y)/4) := by
    by_cases h₀ : π = 0
    · simp [h₀]
    have C := Local.cast hπ h₀ hφ hφ ha hb hf hf hr hδ
    refine (C.product fun X hX => (Local.continuousAt_seq fun Y hY => (cross_mass W ha hb (C.mark_closed hX 0) hr hδ
      ((C.closed hX).trans_lt hr)).2 Y hY).div_const 4).integrable_of_hasCompactSupport
        (HasCompactSupport.intro (isCompact_closedBall (0:Point 2) r) fun X hX => ?_)
    by_contra hn
    exact hX (mem_closedBall_zero_iff.mpr (hπ.inside X (left_ne_zero_of_mul hn)))
  have hnn (X : Point 2) : 0 ≤ π X*((∫ y, φ y*crossValue ν 𝒰 v a b X y)/4) := by
    by_cases hX : π X = 0
    · rw [hX,zero_mul]
    · exact mul_nonneg (hπ.nonneg X) (div_nonneg (hn X hX) (by norm_num))
  rw [double,ofReal_integral_eq_lintegral_ofReal hi (.of_forall hnn)]
  refine lintegral_congr fun X => ?_
  by_cases hX : π X = 0
  · simp [hX]
  · rw [hm X hX,ENNReal.ofReal_mul (hπ.nonneg X)]

/-- The reading of large free boxes with separated marks and distant legs. -/
theorem far_limit (W : World ν η 𝒰 v) (hφ : Window φ r) (hψ : Window ψ r) (hf : Far δ (flatten φ) (flatten ψ)) (h₁ : ∀ x, 0 ≤ a x) (h₂ : ∀ x, 0 ≤ b x)
    (ha : Leg t (flatten a)) (hb : Leg t (flatten b)) (hr : r < t) (hδ : 0 < δ) : ∃ Λ₀ : ℕ → Finset Site, ∀ (Λ : ℕ → Finset Site) (o : ∀ i, ↥(Λ i)),
      (∀ᶠ i in (𝒰:Filter ℕ), Λ₀ i ⊆ Λ i) → Tendsto (fun i => (medium W.joint.free (v i) (full (crate (Λ i) (o i))) (full_nonneg _)).read
        ((medium W.joint.free (v i) (full (crate (Λ i) (o i))) (full_nonneg _)).spot a) [φ,ψ] b) 𝒰
          (𝓝 (double (flatten φ) (flatten ψ) ((limitField ν 𝒰 v t).n (flatten a) (flatten b)))) := by
  obtain ⟨Λ₀,h⟩ := cross_limits W (flatten_spread hφ) (flatten_spread hψ) hf ha hb hr hδ
  refine ⟨Λ₀,fun Λ o hΛ => ?_⟩
  simp only [read_cross W.joint.free (o _) _ h₁ hφ.nonneg hψ.nonneg h₂]
  rw [double_cross W (flatten_spread hφ) (flatten_spread hψ) hf ha hb hr hδ]
  exact ENNReal.tendsto_ofReal (h Λ hΛ)

/-- Parts of two windows have at most the full mass. -/
theorem double_parts {T : Type*} (A : Finset T) {π φ : Point 2 → ℝ} {χ ω : T → Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ}
    (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) (hχ : ∀ p, Continuous (χ p)) (hω : ∀ p, Continuous (ω p))
    (h₀ : ∀ p X, 0 ≤ χ p X) (h₁ : ∀ p X, 0 ≤ ω p X) (h : ∀ X Y, ∑ p ∈ A, χ p X*ω p Y ≤ π X*φ Y) (hπ : ∀ X, 0 ≤ π X) :
    ∑ p ∈ A, double (χ p) (ω p) H ≤ double π φ H := by
  have e (χ ω : Point 2 → ℝ) (hχ : ∀ X, 0 ≤ χ X) : double χ ω H =
      ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (χ X*ω Y)*ENNReal.ofReal (H X Y) := by
    rw [double]
    refine lintegral_congr fun X => ?_
    rw [Local.mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun Y => ?_
    rw [ENNReal.ofReal_mul (hχ X),mul_assoc]
  have m (p : T) : Measurable fun q : Point 2 × Point 2 => ENNReal.ofReal (χ p q.1*ω p q.2)*ENNReal.ofReal (H q.1 q.2) :=
    (((hχ p).measurable.comp measurable_fst).mul ((hω p).measurable.comp measurable_snd)).ennreal_ofReal.mul hH.ennreal_ofReal
  simp only [e _ _ (h₀ _),e π φ hπ]
  rw [← lintegral_finsetSum _ fun p _ => (m p).lintegral_prod_right']
  refine lintegral_mono fun X => ?_
  have s := lintegral_finsetSum (μ := volume) A (f := fun p Y => ENNReal.ofReal (χ p X*ω p Y)*ENNReal.ofReal (H X Y))
    fun p _ => (m p).comp measurable_prodMk_left
  refine s.ge.trans (lintegral_mono fun Y => ?_)
  simp only [← Finset.sum_mul]
  rw [← ENNReal.ofReal_sum_of_nonneg fun p _ => mul_nonneg (h₀ p X) (h₁ p Y)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h X Y)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Local
end
