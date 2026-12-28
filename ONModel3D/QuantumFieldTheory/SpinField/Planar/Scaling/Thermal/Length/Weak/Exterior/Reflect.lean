module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Star.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Mirror

@[expose] public section
noncomputable section

/-! Take the thermodynamic limit at fixed field strength, on the same finite attachment set as the original graph. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory Filter StatisticalMechanics PhaseDiagram NonGaussian
open LayerBridge.Twist renaming star → axis
open Ring.Lattice.Certificate renaming phase → spinPhase
open Ring.Lattice.Certificate (continuous_phase)
open Ring.Patch (inclusion)
open scoped Topology

namespace Exterior

variable {Λ : Finset Site} {β t : ℝ}

def pin (A : Finset Site) (t : ℝ) (σ : SpinConfiguration 2) := axis A id t 1 (spinPhase σ)

theorem continuous_pin (A : Finset Site) (t : ℝ) : Continuous (pin A t) :=
  by
    have h : Continuous (axis A id t (1 : Site → Circle)) :=
      continuous_curry _ (LayerBridge.Twist.continuous_star A id t)
    exact h.comp continuous_phase

def mass (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) (t : ℝ) :=
  ∫ σ, pin A t σ ∂ν.toMeasure

theorem mass_pos (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) (t : ℝ) :
    0 < mass ν A t :=
  integral_exp_pos ((continuous_pin A t).integrable_of_hasCompactSupport (.of_compactSpace _))

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (A : Finset Site) (x v : Site) (t : ℝ) :=
  (∫ σ, test x v (spinPhase σ) * pin A t σ ∂ν.toMeasure) / mass ν A t

theorem pin_in (S : Finset ↥Λ) (t : ℝ) (z : ↥Λ → Circle) :
    pin (S.image Subtype.val) t (Ring.Endpoint.spin Λ z) = axis S id t 1 z := by
  rw [pin,axis,axis,Finset.sum_image Subtype.val_injective.injOn]
  refine congrArg (fun r => Real.exp (t*r)) (Finset.sum_congr rfl fun x _ => ?_)
  rw [Ring.Star.phase_in z x.property,Pi.one_apply,Pi.one_apply]

theorem finite_reading (hβ : 0 ≤ β) (S : Finset ↥Λ) (x v : ↥Λ) (t : ℝ) :
    reading (XY.freeLaw β Λ) (S.image Subtype.val) x.val v.val t =
      ratio (Bridge.freeGraph hβ Λ) S x v t := by
  have hm := continuous_pin (S.image Subtype.val) t
  have hc : Continuous (fun σ => test x.val v.val (spinPhase σ) * pin (S.image Subtype.val) t σ) :=
    ((continuous_test x.val v.val).comp continuous_phase).fun_mul hm
  have hp := (XY.partition_pos (Bridge.freeGraph hβ Λ).charge (fun _ => β) 1).ne'
  rw [reading,mass,Ring.Star.free_average hβ Λ hc,Ring.Star.free_average hβ Λ hm,
    XY.angleAverage,XY.angleAverage,div_div_div_cancel_right₀ hp,ratio]
  simp only [Function.comp_def,pin_in,tilt_eq,test,Ring.Star.phase_in _ x.property,
    Ring.Star.phase_in _ v.property]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact (mul_assoc _ _ _).trans (congrArg (_ * ·) (mul_comm _ _))
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    exact mul_comm ..

theorem limit_reading (hβ : 0 ≤ β) (A : Finset Site) (x v : Site) (t : ℝ) :
    Tendsto (fun Ω => reading (XY.freeLaw β Ω) A x v t) atTop
      (𝓝 (reading (XY.freeState β) A x v t)) := by
  have ht := XY.tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S)
  have hm := continuous_pin A t
  have hc := ((continuous_test x v).comp continuous_phase).fun_mul hm
  exact (((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hc⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht).div
    (((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_,hm⟩ : C(SpinConfiguration 2,ℝ))).tendsto _).comp ht) (mass_pos _ _ _).ne'

theorem ratio_le (hβ : 0 ≤ β) (S : Finset ↥Λ) (x v : ↥Λ) (ht : 0 ≤ t) :
    ratio (Bridge.freeGraph hβ Λ) S x v t ≤
      reading (XY.freeState β) (S.image Subtype.val) x.val v.val t := by
  refine ge_of_tendsto (limit_reading hβ _ _ _ t) ?_
  filter_upwards [eventually_ge_atTop Λ] with Ω hΩ
  refine (ratio_mono hβ hΩ S x v ht).trans_eq ?_
  have he : (S.map (inclusion hΩ)).image Subtype.val = S.image Subtype.val := by
    rw [Finset.map_eq_image,Finset.image_image]
    rfl
  rw [← finite_reading,he]
  rfl

theorem hard_le (hβ : 0 ≤ β) (S : Finset ↥Λ) (x v : ↥Λ) {D : ℝ}
    (h : ∀ t : ℝ, 0 ≤ t →
      reading (XY.freeState β) (S.image Subtype.val) x.val v.val t ≤ D) :
    hard (Bridge.freeGraph hβ Λ) S x v ≤ D :=
  le_of_tendsto (limit _ _ _ _)
    ((eventually_ge_atTop (0:ℝ)).mono fun t ht => (ratio_le hβ S x v ht).trans (h t ht))

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

/-! A bounded transfer across the conditioning annulus bounds the joint partition ratio of two arbitrary aligned finite fields. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory hiding average
open Filter StatisticalMechanics PhaseDiagram NonGaussian
open LayerBridge.Twist (given marginal average continuous_marginal star_congr star_pos integral_marginal)
open LayerBridge.Twist renaming star → axis
open Bridge.Prediction (observedSites mem_observedSites)
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open scoped Topology

namespace Exterior

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {S T : Finset V} {t C β : ℝ}

theorem tilt_average (g : Bridge.Graph V E) (hd : Disjoint S T) (ht : 0 ≤ t)
    (hp : ∀ y, given S T (XY.angleWeight g.charge g.coupling 1) 1 y ≤
      C * marginal S (XY.angleWeight g.charge g.coupling 1) 1) :
    let W := XY.angleWeight g.charge g.coupling 1
    average W (fun z => axis S id t 1 z * axis T id t 1 z) ≤
      C * (average W (axis S id t 1) * average W (axis T id t 1)) := by
  intro W
  let F := axis S id t (1 : V → Circle)
  have hw : Continuous W := XY.continuous_angleWeight _ _ _
  have hf : Continuous F := continuous_curry _ (LayerBridge.Twist.continuous_star S id t)
  have he (z w) (h : ∀ i ∈ S, z i = w i) : F z = F w := star_congr S id t 1 z w h
  have hi {U : (V → Circle) → ℝ} (hu : Continuous U) :
      Integrable (fun z => F z * marginal S U z) (XY.product V) :=
    (hf.fun_mul (continuous_marginal S hu)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm := integral_mono (hi (tilt_continuous g T t)) ((hi hw).const_mul C)
    (fun z => (mul_le_mul_of_nonneg_left (tilt_marginal g hd ht hp z)
      (star_pos _ _ _ _ _).le).trans_eq (mul_left_comm _ _ _))
  rw [integral_const_mul,integral_marginal (tilt_continuous g T t) hf he,
    integral_marginal hw hf he] at hm
  have hn : 0 < ∫ z, tilt g T t z ∂XY.product V :=
    integral_exp_pos ((tilt_continuous g T t).integrable_of_hasCompactSupport (.of_compactSpace _))
  have h₀ : 0 ≤ average W (axis T id t 1) := div_nonneg (integral_nonneg
    (fun _ => mul_nonneg (star_pos ..).le (Real.exp_pos _).le)) (XY.partition_pos ..).le
  rw [← mul_assoc C]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hm h₀)
  have h₁ (z : V → Circle) : axis T id t 1 z * W z = tilt g T t z := by
    rw [tilt_eq,mul_comm]
  have h₂ (z : V → Circle) : axis S id t 1 z * axis T id t 1 z * W z = F z * tilt g T t z := by
    rw [mul_assoc,h₁]
  unfold average
  simp_rw [h₂,h₁]
  rw [← mul_div_assoc,div_mul_cancel₀ _ hn.ne']

def both (ν : ProbabilityMeasure (SpinConfiguration 2)) (A B : Finset Site) (t : ℝ) :=
  ∫ σ, pin A t σ * pin B t σ ∂ν.toMeasure

private theorem supported {A Λ : Finset Site} (hA : A ⊆ Λ) :
    (observedSites Λ A).image Subtype.val = A := by
  ext x
  refine Finset.mem_image.trans ⟨?_,fun hx => ⟨⟨x,hA hx⟩,(mem_observedSites _ _ _).mpr hx,rfl⟩⟩
  rintro ⟨i,hi,rfl⟩
  exact (mem_observedSites _ _ _).mp hi

theorem finite_joint (hp : ExteriorPin C) (hβ : 0 ≤ β) (hu : β ≤ betaChi) (ht : 0 ≤ t)
    {R : ℕ} (hR : 1 ≤ R) (c : Site) (A B : Finset Site)
    (hA : ∀ x ∈ A, ‖x - c‖ ≤ 2 * (R : ℝ)) (hB : ∀ x ∈ B, 10 * (R : ℝ) ≤ ‖x - c‖)
    {Λ : Finset Site} (ha : A ⊆ Λ) (hb : B ⊆ Λ) :
    both (XY.freeLaw β Λ) A B t ≤ C * (mass (XY.freeLaw β Λ) A t * mass (XY.freeLaw β Λ) B t) := by
  let S := observedSites Λ A
  let T := observedSites Λ B
  have hi (x : ↥Λ) (hx : x ∈ S) := hA x.val ((mem_observedSites _ _ _).mp hx)
  have ho (x : ↥Λ) (hx : x ∈ T) := hB x.val ((mem_observedSites _ _ _).mp hx)
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun x hx hx' => ?_
    linarith only [hi x hx,ho x hx',show 0 < (R:ℝ) from Nat.cast_pos.mpr hR]
  have he := tilt_average (Bridge.freeGraph hβ Λ) hd ht (hp R hR c Λ S T hi ho β hβ hu 1)
  have hs (z) : pin A t (Ring.Endpoint.spin Λ z) = axis S id t 1 z := by
    simpa only [S,supported ha] using pin_in S t z
  have ht' (z) : pin B t (Ring.Endpoint.spin Λ z) = axis T id t 1 z := by
    simpa only [T,supported hb] using pin_in T t z
  rw [both,mass,mass,Ring.Star.free_average hβ Λ ((continuous_pin A t).fun_mul (continuous_pin B t)),
    Ring.Star.free_average hβ Λ (continuous_pin A t),Ring.Star.free_average hβ Λ (continuous_pin B t)]
  simp only [Function.comp_def,hs,ht']
  exact he

theorem joint_bound (hp : ExteriorPin C) (hβ : 0 ≤ β) (hu : β ≤ betaChi) (ht : 0 ≤ t)
    {R : ℕ} (hR : 1 ≤ R) (c : Site) (A B : Finset Site)
    (hA : ∀ x ∈ A, ‖x - c‖ ≤ 2 * (R : ℝ)) (hB : ∀ x ∈ B, 10 * (R : ℝ) ≤ ‖x - c‖) :
    both (XY.freeState β) A B t ≤ C * (mass (XY.freeState β) A t * mass (XY.freeState β) B t) := by
  have h {F : SpinConfiguration 2 → ℝ} (hc : Continuous F) :
      Tendsto (fun Λ => ∫ σ, F σ ∂(XY.freeLaw β Λ).toMeasure)
        atTop (𝓝 (∫ σ, F σ ∂(XY.freeState β).toMeasure)) :=
    ((ProbabilityMeasure.continuous_integral_continuousMap
      (⟨F, hc⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp
        (XY.tendsto_freeLaw hβ (Ω := id) (fun S => eventually_ge_atTop S))
  refine le_of_tendsto_of_tendsto (h ((continuous_pin A t).fun_mul (continuous_pin B t)))
    (((h (continuous_pin A t)).mul (h (continuous_pin B t))).const_mul C) ?_
  filter_upwards [eventually_ge_atTop A,eventually_ge_atTop B] with Λ ha hb
  exact finite_joint hp hβ hu ht hR c A B hA hB ha hb

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

/-! Reflect a mixed three-point observable against one external patch. The joint field normalizer is controlled by the pin comparison and cancels before the field is made hard. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics.PhaseDiagram NonGaussian Dipole
open Ring.Lattice.Certificate renaming phase → spinPhase
open Ring.Lattice.Certificate (continuous_phase Reading echo reflect)
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open scoped ComplexConjugate

namespace Exterior

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B : Finset Site} {n : Normal}
    {k : ℤ} {C β t : ℝ} {R : ℕ} {x v : Site}

def signal (x v : Site) (σ : SpinConfiguration 2) : ℂ :=
  ((spinPhase σ v / (spinPhase σ x * spinPhase σ x) : Circle) : ℂ)

def fieldWord (B : Finset Site) (t : ℝ) (σ : SpinConfiguration 2) : ℂ := pin B t σ

theorem continuous_signal (x v : Site) : Continuous (signal x v) :=
  continuous_subtypeVal.comp (((continuous_apply v).comp continuous_phase).div'
    (((continuous_apply x).comp continuous_phase).mul ((continuous_apply x).comp continuous_phase)))

theorem signal_local (hx : x ∈ A) (hv : v ∈ A) : Ring.Lattice.Certificate.Local A (signal x v) := by
  intro σ τ h
  have he (i : Site) (hi : i ∈ A) : spinPhase σ i = spinPhase τ i := congrArg XY.point (h hi)
  rw [signal,signal,he _ hx,he _ hv]

theorem field_local (B : Finset Site) (t : ℝ) : Ring.Lattice.Certificate.Local B (fieldWord B t) := by
  intro σ τ h
  exact congrArg Complex.ofReal (StatisticalMechanics.LayerBridge.Twist.star_congr B id t 1 _ _
    (fun i hi => congrArg XY.point (h hi)))

theorem pin_image (A : Finset Site) (t : ℝ) (n : Normal) (k : ℤ) (σ : SpinConfiguration 2) :
    pin (A.image (n.mirror k)) t σ = pin A t (σ ∘ n.mirror k) := by
  unfold pin StatisticalMechanics.LayerBridge.Twist.star
  rw [Finset.sum_image (n.mirror_isometry k).injective.injOn]
  rfl

theorem mass_image (hr : IsReflectionPositiveState ν.toMeasure) (A : Finset Site)
    (t : ℝ) (n : Normal) (k : ℤ) :
    mass ν (A.image (n.mirror k)) t = mass ν A t := by
  have hm := n.mirror_preserving hr k
  have he := integral_map hm.aemeasurable (f := pin A t) (by
    rw [hm.map_eq]
    exact (continuous_pin A t).aestronglyMeasurable)
  rw [hm.map_eq] at he
  simp only [mass,pin_image]
  exact he.symm

theorem field_echo (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal) (k : ℤ)
    (B : Finset Site) (t : ℝ) :
    echo ν n k (fieldWord B t) = both ν B (B.image (n.mirror k)) t := by
  simp only [echo,realPair,reflect,fieldWord,Complex.conj_ofReal,← Complex.ofReal_mul,
    Complex.ofReal_re,both,pin_image]

theorem read_pair (ν : ProbabilityMeasure (SpinConfiguration 2)) (B : Finset Site)
    (x v : Site) (t : ℝ) :
    reading ν B x v t = realPair ν (signal x v) (fieldWord B t) / mass ν B t := by
  simp only [reading,realPair,signal,fieldWord,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,test,XY.re]

theorem reflected (hr : IsReflectionPositiveState ν.toMeasure)
    (hx : x ∈ A) (hv : v ∈ A) (hs : Side n k A B) (t : ℝ) :
    realPair ν (signal x v) (fieldWord B t) ^ 2 ≤
      echo ν n k (signal x v) * echo ν n k (fieldWord B t) := by
  have hc : Continuous (fieldWord B t) := Complex.continuous_ofReal.comp (continuous_pin B t)
  rcases hs with ⟨hs,ht⟩ | ⟨hs,ht⟩
  · exact Reflection.complex_sq_le hr n (le_refl k)
      A.finite_toSet (fun x hx => hs x hx) B.finite_toSet (fun x hx => ht x hx)
      (continuous_signal _ _) (signal_local hx hv) hc (field_local B t)
  · rw [realPair_comm,mul_comm]
    exact Reflection.complex_sq_le hr n (le_refl k)
      B.finite_toSet (fun x hx => ht x hx) A.finite_toSet (fun x hx => hs x hx)
      hc (field_local B t) (continuous_signal _ _) (signal_local hx hv)

theorem field_bound (hp : ExteriorPin C) (hβ : β ∈ Set.Ioc 0 betaChi) (ht : 0 ≤ t)
    (hR : 1 ≤ R) (c : Site)
    (hx : x ∈ A) (hv : v ∈ A) (hs : Side n k A B)
    (hB : ∀ y ∈ B, ‖y - c‖ ≤ 2 * (R:ℝ)) (ho : ∀ y ∈ B, 10 * (R:ℝ) ≤ ‖n.mirror k y - c‖) :
    reading (XY.freeState β) B x v t ^ 2 ≤ C * echo (XY.freeState β) n k (signal x v) := by
  have hr := (free_regular hβ).reflection
  have h₁ := joint_bound hp hβ.1.le hβ.2 ht hR c B (B.image (n.mirror k)) hB fun y hy => by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hy
    exact ho u hu
  rw [mass_image hr,← sq,← field_echo] at h₁
  have h₂ : 0 ≤ echo (XY.freeState β) n k (signal x v) := by
    refine Reflection.complex_nonneg hr n A.finite_toSet ?_ (continuous_signal _ _) (signal_local hx hv)
    rcases hs with hs|hs
    · exact .inl fun x hx => hs.1 x hx
    · exact .inr fun x hx => hs.1 x hx
  rw [read_pair,div_pow,div_le_iff₀ (pow_pos (mass_pos ..) _)]
  exact (reflected hr hx hv hs t).trans
    ((mul_le_mul_of_nonneg_left h₁ h₂).trans_eq (by ring))

theorem hard_bound (hp : ExteriorPin C) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hR : 1 ≤ R) (c : Site) {Λ : Finset Site} (T : Finset ↥Λ) (x v : ↥Λ)
    (hx : x.val ∈ A) (hv : v.val ∈ A) (hs : Side n k A (T.image Subtype.val))
    (hB : ∀ y ∈ T.image Subtype.val, ‖y - c‖ ≤ 2 * (R:ℝ))
    (ho : ∀ y ∈ T.image Subtype.val, 10 * (R:ℝ) ≤ ‖n.mirror k y - c‖) :
    hard (Bridge.freeGraph hβ.1.le Λ) T x v ≤
      Real.sqrt (C * echo (XY.freeState β) n k (signal x.val v.val)) := by
  refine hard_le hβ.1.le T x v fun t ht => ?_
  exact Real.le_sqrt_of_sq_le (field_bound hp hβ ht hR c hx hv hs hB ho)

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
