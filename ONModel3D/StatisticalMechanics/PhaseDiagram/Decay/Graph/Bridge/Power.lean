module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge.Alternate

/-! The even moments of a weighted time of the first bridge, reconnect/transverse.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge

open MeasureTheory Set
open scoped ENNReal NNReal ComplexConjugate
open StatisticalMechanics.LeeYang (mean)
open LayerBridge.Capacity (exchange)
open Product (labels table)
open QuantumFieldTheory.SpinField.NonGaussian
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (Reading Z act mix)
open QuantumFieldTheory.SpinField.Critical.Charge (coord Transverse spinProj)
open Duration Duration.Cut
open MvPolynomial (X C)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N} {k : ℕ}
  {u v : E → I} {J : E → ℝ} {G : (I → Transverse i j) → ℝ} {P M : Multiset (I → ℝ)}

theorem planar_labels (hP : ∀ f ∈ P, 0 ≤ f) (hM : ∀ f ∈ M, 0 ≤ f) (σ : I → Spin N) :
    Cut.planar (fun x => coord i j (σ x)) (tablet P M) = labels i j P M σ := by
  have h := planar_tablet (i := i) (j := j) hP hM 1 σ
  have hs : shade (1 : I → ℝ) = id := funext shade_one
  simpa only [hs, Multiset.map_id, Pi.one_apply, Real.sqrt_one, Complex.ofReal_one, one_mul] using h

/-- The product of weighted double labels of both signs is a power of the modulus. -/
theorem planar_square_power {a : I → ℝ} (ha : 0 ≤ a) (w : I → ℂ) (l : ℕ) :
    Cut.planar w (plus (fun x => (a x).toNNReal) ^ l * minus (fun x => (a x).toNNReal) ^ l) =
      ((‖∑ x, (a x : ℂ) * w x ^ 2‖ ^ (2 * l) : ℝ) : ℂ) := by
  have hc (x : I) : (algebraMap ℝ≥0 ℂ) (a x).toNNReal = (a x : ℂ) :=
    congrArg Complex.ofReal (Real.coe_toNNReal _ (ha x))
  have hp : Cut.planar w (plus fun x => (a x).toNNReal) = ∑ x, (a x : ℂ) * w x ^ 2 := by
    rw [plus, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_mul, Cut.planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, Sum.elim_inl, hc, sq]
  have hm : Cut.planar w (minus fun x => (a x).toNNReal) = conj (∑ x, (a x : ℂ) * w x ^ 2) := by
    rw [minus, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [map_mul, Cut.planar, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_X, Sum.elim_inr, hc, sq, Complex.conj_ofReal]
  rw [map_mul, map_pow, map_pow, hp, hm, ← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← pow_mul]

variable [DecidableEq I]

/-- The even moments of a weighted time of the first bridge. -/
theorem bridges_power (hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (hG : Continuous G) (h₀ : 0 ≤ G)
    {f h : Fin (k + 1) → I → ℝ} (hf : ∀ l, 0 ≤ f l) (hh : ∀ l, 0 ≤ h l) (hP : ∀ f ∈ P, 0 ≤ f)
    (hM : ∀ f ∈ M, 0 ≤ f) {a : I → ℝ} (ha : 0 ≤ a) (l : ℕ) :
    ∫⁻ T, ENNReal.ofReal ((∑ x, a x * T 0 x) ^ (2 * l)) *
        ENNReal.ofReal (level u v J i j (1 - total T) G P M) ∂bridges (graph u v J hJ) i j f h ≤
      ((2 * l).factorial : ℝ≥0∞) * ENNReal.ofReal (mean (exchange u v J) fun σ =>
        (labels i j (ends f + P) (ends h + M) σ).re *
          ‖∑ x, (a x : ℂ) * coord i j (σ x) ^ 2‖ ^ (2 * l) *
            G fun x => (spinProj i j (σ x)).val) := by
  let g := graph u v J hJ
  let α : I → ℝ≥0 := fun x => (a x).toNNReal
  have hφ : Measurable (tilt g G) := measurable_tilt g hG
  let p := tablet P M
  let F := blend (flat I i j) (tilt g G) (Duration.Cut.value g p)
  let B : Reading I := fun r => F r / vacancy g i j r
  have hF : Measurable F := measurable_blend _ hφ (measurable_value g p)
  have hB : Measurable B := hF.div (measurable_vacancy g i j)
  let D (t : I → ℝ) : ℝ≥0∞ := elapsed α 1 (1 - t) ^ (2 * l)
  have hD : Measurable D :=
    ((measurable_elapsed α 1).comp (measurable_const.sub measurable_id)).pow_const _
  have hl : ∫⁻ T, ENNReal.ofReal ((∑ x, a x * T 0 x) ^ (2 * l)) *
      ENNReal.ofReal (level u v J i j (1 - total T) G P M) ∂bridges g i j f h =
        ∫⁻ T, D (T 0) * B (1 - total T) ∂bridges g i j f h := by
    refine lintegral_congr_ae ?_
    filter_upwards [bridges_support (i := i) (j := j) g f h] with T hT
    have hr : ∀ x, 0 < (1 - total T) x := fun x => sub_pos.mpr (hT.2 x)
    have hb : ENNReal.ofReal (level u v J i j (1 - total T) G P M) = B (1 - total T) := by
      change _ = blend _ _ _ (1 - total T) / _
      rw [← level_vacancy hij hJ hr hG h₀ hP hM, ENNReal.mul_div_cancel_right
        (vacancy_ne_zero hij hJ hr) (vacancy_ne_top hij hJ hr)]
    have hs : elapsed α 1 (1 - T 0) = ENNReal.ofReal (∑ x, a x * T 0 x) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun x _ => mul_nonneg (ha x) (hT.1 0 x)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ENNReal.ofReal_mul (ha x), Pi.sub_apply, sub_sub_cancel]
      rfl
    have hn : 0 ≤ ∑ x, a x * T 0 x :=
      Finset.sum_nonneg fun x _ => mul_nonneg (ha x) (hT.1 0 x)
    change _ = elapsed α 1 (1 - T 0) ^ (2 * l) * _
    rw [hb, hs, ENNReal.ofReal_pow hn]
  let H := joint g k (Fin.tail f) (Fin.tail h) F
  have hH : Measurable H := measurable_joint g k _ _ hF
  let t := tablet (ends (Fin.tail f)) (ends (Fin.tail h))
  have hle (s : I → ℝ) (hs : 0 ≤ s) :
      joint g k (Fin.tail f) (Fin.tail h) (Duration.Cut.value g p) s ≤
        Duration.Cut.value g (t * p) s := joint_value_le g k _ _ p hs
  have hk : cuts g α (h 0) H (2 * l) (f 0) 1 ≤ blend (flat I i j) (tilt g G)
      (Duration.Cut.value g (tablet (ends f + P) (ends h + M) * (plus α ^ l * minus α ^ l))) 1 := by
    have he : tablet (ends f + P) (ends h + M) * (plus α ^ l * minus α ^ l) =
        (∑ x, C (f 0 x).toNNReal * X (Sum.inl x)) * (Cut.outer (fun x => (h 0 x).toNNReal) *
          (t * p * (plus α ^ l * minus α ^ l))) := by
      rw [ends_cons, ends_cons, Multiset.cons_add, Multiset.cons_add, tablet_cons, tablet_add]
      ring
    have hj : H = blend (flat I i j) (tilt g G)
        (joint g k (Fin.tail f) (Fin.tail h) (Duration.Cut.value g p)) :=
      joint_blend g _ hφ (measurable_value g p) k _ _
    rw [hj, cuts_blend g _ α _ _ _ hφ (measurable_joint g k _ _ (measurable_value g p)), he]
    exact blend_mono _ fun s hs _ =>
      (cuts_mono g α _ _ _ hs fun r hr _ => hle r hr).trans (cuts_window g α (f 0) (hh 0) _ l hs)
  have hp := cuts_power g α (h 0) hH (2 * l) 0 (f 0) zero_le_one
  rw [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add] at hp
  have hs : (fun r : I → ℝ => D (1 - r) * H r) = fun r => elapsed α 1 r ^ (2 * l) * H r := by
    funext r
    change elapsed α 1 (1 - (1 - r)) ^ (2 * l) * _ = _
    rw [sub_sub_cancel]
  have hm (r : I → ℝ) (hr : ∀ x, 0 < r x) : B r * vacancy g i j r = F r :=
    ENNReal.div_mul_cancel (vacancy_ne_zero hij hJ hr) (vacancy_ne_top hij hJ hr)
  have hn {f : Fin (k + 1) → I → ℝ} {P : Multiset (I → ℝ)} (hf : ∀ l, 0 ≤ f l)
      (hP : ∀ f ∈ P, 0 ≤ f) : ∀ p ∈ ends f + P, 0 ≤ p := fun p hp =>
    (Multiset.mem_add.mp hp).elim (ends_nonneg hf p) (hP p)
  rw [hl, bridges_first g f h hD hB hF hm]
  change act (mix g (f 0) (h 0)) (fun r => D (1 - r) * H r) 1 / _ ≤ _
  rw [hs]
  change cuts g α (h 0) (fun r => elapsed α 1 r ^ (2 * l) * H r) 0 (f 0) 1 / _ ≤ _
  rw [hp, mul_div_assoc]
  refine mul_le_mul_right ((ENNReal.div_le_div_right hk _).trans_eq ?_) _
  rw [poly_vacancy hij hJ hG h₀]
  refine congrArg (fun F => ENNReal.ofReal (mean (exchange u v J) F)) (funext fun σ => ?_)
  rw [map_mul, planar_labels (hn hf hP) (hn hh hM), planar_square_power ha,
    Complex.re_mul_ofReal]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Graph.Bridge
end
