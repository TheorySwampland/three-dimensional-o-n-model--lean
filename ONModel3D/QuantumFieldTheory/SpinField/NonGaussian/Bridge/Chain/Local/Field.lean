module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Leg

/-! The limit readings of one, two and three marks between leg windows, and the inequalities which they satisfy. A base site carries the first mark. The other marks are integrated against windows away from the base site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation
open scoped ENNReal Topology

/-- The readings of a leg, of a pair of legs, of one arm, of a pair of legs with an arm, and of a pair of arms at a base site. The mark of an arm lies between the base site and its leg window. -/
structure Field where
  A : (Point 2 → ℝ) → Point 2 → ℝ
  J : (Point 2 → ℝ) → (Point 2 → ℝ) → Point 2 → ℝ
  w : (Point 2 → ℝ) → Point 2 → Point 2 → ℝ
  n : (Point 2 → ℝ) → (Point 2 → ℝ) → Point 2 → Point 2 → ℝ
  s : (Point 2 → ℝ) → (Point 2 → ℝ) → Point 2 → Point 2 → Point 2 → ℝ

/-- A reading integrated against one mark window. -/
def mass (ψ F : Point 2 → ℝ) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (ψ y) * ENNReal.ofReal (F y)

/-- A reading integrated against two mark windows. -/
def double (ψ χ : Point 2 → ℝ) (F : Point 2 → Point 2 → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (ψ y) * mass χ (F y)

/-- The laws of the readings on legs at distance t from the origin and sites within t. -/
structure Law (F : Field) (t : ℝ) : Prop where
  pos : 0 < t
  measurable_w : ∀ b, Leg t b → Measurable fun p : Point 2 × Point 2 => F.w b p.1 p.2
  measurable_n : ∀ a b, Leg t a → Leg t b → Measurable fun p : Point 2 × Point 2 => F.n a b p.1 p.2
  measurable_s : ∀ a b, Leg t a → Leg t b →
    Measurable fun p : Point 2 × Point 2 × Point 2 => F.s a b p.1 p.2.1 p.2.2
  linear_A : ∀ x, Linear t fun b => F.A b x
  linear_J : ∀ b x, Leg t b → Linear t fun a => F.J a b x
  linear_w : ∀ x y, Linear t fun b => F.w b x y
  linear_n : ∀ b x y, Leg t b → Linear t fun a => F.n a b x y
  linear_s : ∀ b x y z, Leg t b → Linear t fun a => F.s a b x y z
  symm_J : ∀ a b x, F.J a b x = F.J b a x
  symm_n : ∀ a b x y, F.n a b x y = F.n b a y x
  symm_s : ∀ a b x y z, F.s a b x y z = F.s b a x z y
  move_A : ∀ b x h, Leg t b → Leg t (move h b) → ‖x‖ < t → ‖x+h‖ < t → F.A (move h b) (x+h) = F.A b x
  move_w : ∀ b x y h, Leg t b → Leg t (move h b) → ‖x‖ < t → ‖y‖ < t → ‖x+h‖ < t → ‖y+h‖ < t →
    F.w (move h b) (x+h) (y+h) = F.w b x y
  move_n : ∀ a b x y h, Leg t a → Leg t b → Leg t (move h a) → Leg t (move h b) → ‖x‖ < t → ‖y‖ < t →
    ‖x+h‖ < t → ‖y+h‖ < t → F.n (move h a) (move h b) (x+h) (y+h) = F.n a b x y
  move_s : ∀ a b x y z h, Leg t a → Leg t b → Leg t (move h a) → Leg t (move h b) → ‖x‖ < t → ‖y‖ < t →
    ‖z‖ < t → ‖x+h‖ < t → ‖y+h‖ < t → ‖z+h‖ < t →
      F.s (move h a) (move h b) (x+h) (y+h) (z+h) = F.s a b x y z
  continuous_A : ∀ b, Leg t b → ContinuousOn (F.A b) {x | ‖x‖ < t}
  continuous_J : ∀ a b, Leg t a → Leg t b → ContinuousOn (F.J a b) {x | ‖x‖ < t}
  continuous_w : ∀ b, Leg t b →
    ContinuousOn (fun p : Point 2 × Point 2 => F.w b p.1 p.2) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}
  continuous_n : ∀ a b, Leg t a → Leg t b →
    ContinuousOn (fun p : Point 2 × Point 2 => F.n a b p.1 p.2) {p | ‖p.1‖ < t ∧ ‖p.2‖ < t ∧ p.1 ≠ p.2}
  continuous_s : ∀ a b, Leg t a → Leg t b →
    ContinuousOn (fun p : Point 2 × Point 2 × Point 2 => F.s a b p.1 p.2.1 p.2.2)
      {p | ‖p.1‖ < t ∧ ‖p.2.1‖ < t ∧ ‖p.2.2‖ < t ∧ p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}
  positive_A : ∀ b x, Leg t b → b ≠ 0 → ‖x‖ < t → 0 < F.A b x
  plain : ∀ a b x, Leg t a → Leg t b → ‖x‖ < t →
    F.A b x^2*F.J a a x - 2*F.A a x*F.A b x*F.J a b x + F.A a x^2*F.J b b x ≤ 0
  form : ∀ a b x ψ, Leg t a → Leg t b → ‖x‖ < t → Mark t x ψ →
    mass ψ (F.w b x) ≠ ⊤ ∧ mass ψ (F.n a b x) ≠ ⊤ ∧ double ψ ψ (F.s b b x) ≠ ⊤ ∧
      F.A a x^2*(double ψ ψ (F.s b b x)).toReal -
        2*F.A a x*(mass ψ (F.w b x)).toReal*(mass ψ (F.n a b x)).toReal +
          F.J a a x*(mass ψ (F.w b x)).toReal^2 ≤ 0

/-- The square of a centred time on the paths through the origin is nonnegative. -/
def Timed (F : Field) (t : ℝ) : Prop :=
  ∀ b ψ, Leg t b → Mark t 0 ψ → double ψ ψ (fun y z => F.s b b y 0 z) ≠ ⊤ → ∀ c : ℝ,
    0 ≤ c^2*F.J b b 0 - 4*c*(mass ψ (F.n b b 0)).toReal +
      2*((double ψ ψ (F.s b b 0)).toReal + 2*(double ψ ψ (fun y z => F.s b b y 0 z)).toReal)

variable {F : Field} {t c : ℝ} {ψ χ φ f g : Point 2 → ℝ} {H : Point 2 → Point 2 → ℝ}

theorem measurable_part (hψ : Continuous ψ) (hf : Measurable f) :
    Measurable fun y => ENNReal.ofReal (ψ y) * ENNReal.ofReal (f y) :=
  hψ.measurable.ennreal_ofReal.mul hf.ennreal_ofReal

theorem mass_window (hψ : 0 ≤ ψ) (hχ : 0 ≤ χ) (hc : Continuous ψ) (hf : Measurable f) :
    mass (ψ+χ) f = mass ψ f + mass χ f := by
  rw [mass,mass,mass,← lintegral_add_left (measurable_part hc hf)]
  exact lintegral_congr fun y => by rw [Pi.add_apply,ENNReal.ofReal_add (hψ y) (hχ y),add_mul]

theorem mass_scale (hc : 0 ≤ c) (ψ f : Point 2 → ℝ) :
    mass (c • ψ) f = ENNReal.ofReal c * mass ψ f := by
  rw [mass,mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun y => by
    rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul hc,mul_assoc]

theorem mass_sum {K : Type*} (T : Finset K) {ψ : K → Point 2 → ℝ} {u : K → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hψ : ∀ k, 0 ≤ ψ k) (hc : ∀ k, Continuous (ψ k)) (hf : Measurable f) :
    mass (∑ k ∈ T, u k • ψ k) f = ∑ k ∈ T, ENNReal.ofReal (u k) * mass (ψ k) f := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [mass]
  | insert k T hk ih =>
    rw [Finset.sum_insert hk,Finset.sum_insert hk,mass_window (smul_nonneg (hu k) (hψ k))
      (Finset.sum_nonneg fun l _ => smul_nonneg (hu l) (hψ l)) ((hc k).const_smul _) hf,
      mass_scale (hu k),ih]

theorem mass_mono (h : ∀ y, ψ y ≠ 0 → ψ y ≤ χ y ∧ f y ≤ g y) : mass ψ f ≤ mass χ g := by
  refine lintegral_mono fun y => ?_
  by_cases hy : ψ y = 0
  · simp only [hy,ENNReal.ofReal_zero,zero_mul,zero_le]
  · exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h y hy).1) (ENNReal.ofReal_le_ofReal (h y hy).2)

theorem mass_move (h : Point 2) (ψ f : Point 2 → ℝ) :
    mass ψ (fun y => f (y+h)) = mass (move h ψ) f := by
  refine Eq.trans (lintegral_congr fun y => ?_) (lintegral_add_right_eq_self
    (fun y => ENNReal.ofReal (move h ψ y) * ENNReal.ofReal (f y)) h)
  rw [move,add_sub_cancel_right]

theorem mass_neg (ψ f : Point 2 → ℝ) : mass ψ (fun y => f (-y)) = mass (fun y => ψ (-y)) f := by
  rw [mass,mass,← lintegral_neg_eq_self]
  exact lintegral_congr fun y => by rw [neg_neg]

theorem measurable_mass (hχ : Continuous χ) (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) :
    Measurable fun y => mass χ (H y) :=
  Measurable.lintegral_prod_right' (f := fun p : Point 2 × Point 2 =>
    ENNReal.ofReal (χ p.2) * ENNReal.ofReal (H p.1 p.2))
      ((hχ.measurable.comp measurable_snd).ennreal_ofReal.mul hH.ennreal_ofReal)

theorem double_mono {G : Point 2 → Point 2 → ℝ} {ψ' χ' : Point 2 → ℝ}
    (h : ∀ y z, ψ y ≠ 0 → χ z ≠ 0 → ψ y ≤ ψ' y ∧ χ z ≤ χ' z ∧ H y z ≤ G y z) :
    double ψ χ H ≤ double ψ' χ' G := by
  refine lintegral_mono fun y => ?_
  by_cases hy : ψ y = 0
  · simp only [hy,ENNReal.ofReal_zero,zero_mul,zero_le]
  by_cases hχ : ∀ z, χ z = 0
  · simp only [mass,hχ,ENNReal.ofReal_zero,zero_mul,lintegral_zero,mul_zero,zero_le]
  obtain ⟨z,hz⟩ := not_forall.mp hχ
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal (h y z hy hz).1)
    (mass_mono fun z hz => (h y z hy hz).2)

theorem double_swap (hψ : Continuous ψ) (hχ : Continuous χ)
    (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) :
    double ψ χ H = double χ ψ fun z y => H y z := by
  have h₁ (y z) : ENNReal.ofReal (ψ y) * (ENNReal.ofReal (χ z) * ENNReal.ofReal (H y z)) =
      ENNReal.ofReal (χ z) * (ENNReal.ofReal (ψ y) * ENNReal.ofReal (H y z)) := mul_left_comm ..
  simp only [double,mass,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,h₁]
  refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact (hχ.measurable.comp measurable_snd).ennreal_ofReal.mul
    ((hψ.measurable.comp measurable_fst).ennreal_ofReal.mul hH.ennreal_ofReal)

/-- The square of a finite combination of marks. -/
theorem double_sum {K : Type*} (T : Finset K) {ψ : K → Point 2 → ℝ} {u : K → ℝ} (hu : ∀ k, 0 ≤ u k)
    (hψ : ∀ k, 0 ≤ ψ k) (hc : ∀ k, Continuous (ψ k))
    (hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2) :
    double (∑ k ∈ T, u k • ψ k) (∑ k ∈ T, u k • ψ k) H =
      ∑ k ∈ T, ∑ l ∈ T, ENNReal.ofReal (u k * u l) * double (ψ k) (ψ l) H := by
  have hy (y : Point 2) : Measurable (H y) := hH.comp (measurable_const.prodMk measurable_id)
  have h₁ (y : Point 2) : ENNReal.ofReal ((∑ k ∈ T, u k • ψ k) y) *
      mass (∑ k ∈ T, u k • ψ k) (H y) = ∑ k ∈ T, ∑ l ∈ T, ENNReal.ofReal (u k * u l) *
        (ENNReal.ofReal (ψ k y) * mass (ψ l) (H y)) := by
    rw [mass_sum T hu hψ hc (hy y),Finset.sum_apply,ENNReal.ofReal_sum_of_nonneg fun k _ =>
      smul_nonneg (hu k) (hψ k) y,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (hu k),ENNReal.ofReal_mul (hu k)]
    ring
  have hm (k l) : Measurable fun y => ENNReal.ofReal (u k * u l) *
      (ENNReal.ofReal (ψ k y) * mass (ψ l) (H y)) :=
    ((hc k).measurable.ennreal_ofReal.mul (measurable_mass (hc l) hH)).const_mul _
  rw [double,lintegral_congr h₁,lintegral_finsetSum _ fun k _ => Finset.measurable_sum _ fun l _ => hm k l]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [lintegral_finsetSum _ fun l _ => hm k l]
  exact Finset.sum_congr rfl fun l _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
