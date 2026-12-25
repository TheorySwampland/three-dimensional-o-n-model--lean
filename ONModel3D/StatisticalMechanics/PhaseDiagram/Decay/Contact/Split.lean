module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Cauchy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Affinity
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Linear

/-! The comparison of the contact with the deficit on a finite graph, summable/contact.md
(3), (4) before the summation over the sites, from the facts on one bridge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact

open MeasureTheory
open LayerBridge.Capacity (exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path (graph ratio reading)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {u v : E → I} {J : E → ℝ}
  {i j k : Fin N} {S B : Finset I} {f : I → ℝ} {t C : ℝ}

/-- The mean of the charge `l` at a site in the field of strength `t * sqrt 2`. -/
def charged (μ : Measure (I → Spin N)) (i j : Fin N) (S : Finset I) (f : I → ℝ) (l : ℕ) (t : ℝ)
    (x : I) : ℝ :=
  corr μ (fun σ => coord i j (σ x) ^ l * (Real.exp (t * √2 * part i S f σ) : ℂ)) / tiltMass μ i S f t

/-- The facts on one bridge which enter the comparison. -/
structure Facts (u v : E → I) (C : ℝ) (hJ : ∀ e, 0 ≤ J e) (i j k : Fin N) (S : Finset I) (f : I → ℝ) (B : Finset I)
    (t : ℝ) : Prop where
  mass : ∫ _q, (1 : ℝ) ∂Path.bridge (N := N) (graph u v J hJ) i S f =
    level (gibbs (N := N) (exchange u v J)) i j S f
  field : ∫ q, ratio (graph u v J hJ) i S f t q ∂Path.bridge (graph u v J hJ) i S f =
    ∑ x ∈ S, f x * ((t / √2)⁻¹ * charged (gibbs (N := N) (exchange u v J)) i j S f 1 t x)
  zero : ∫ q, reading N B q ∂Path.bridge (graph u v J hJ) i S f = 0
  signal : ∫ q, reading N B q * ratio (graph u v J hJ) i S f t q ∂Path.bridge (graph u v J hJ) i S f =
    t ^ 2 / 2 * ∑ x ∈ B, (t / √2)⁻¹ ^ 4 *
      charged (gibbs (N := N) (exchange u v J)) i j S f 4 t x
  first : ∀ x, t / √2 * (reach (gibbs (N := N) (exchange u v J)) i j S f x -
      t ^ 2 / 2 * loss (gibbs (N := N) (exchange u v J)) i j S f x) ≤
    charged (gibbs (N := N) (exchange u v J)) i j S f 1 t x
  fourth : ∀ x, (t ^ 2 / 2) ^ 2 * (touch (gibbs (N := N) (exchange u v J)) i j S f {x} -
      50 * t ^ 2 * leak (gibbs (N := N) (exchange u v J)) i j S f {x}) ≤
    charged (gibbs (N := N) (exchange u v J)) i j S f 4 t x
  square : ∀ s : ℝ, 0 ≤ s → s ≤ t → ∀ a : Fin 3 → I → I → ℝ, (∀ r x y, 0 < a r x y) →
    ∫ q, reading N B q ^ 2 * ratio (graph u v J hJ) i S f s q ∂Path.bridge (graph u v J hJ) i S f ≤
      C * ∑ x ∈ B, ∑ y ∈ B,
        (core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 0 x y) s x y / a 0 x y ^ 2 +
          s ^ 2 * core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 1 x y) s x y / a 1 x y ^ 4 +
          s ^ 4 * core (gibbs (N := N) (exchange u v J)) i j k S f 4 (a 2 x y) s x y / a 2 x y ^ 6)

variable {hJ : ∀ e, 0 ≤ J e}

instance gibbs_probability : IsProbabilityMeasure (gibbs (N := N) (exchange u v J)) := by
  have hc : Continuous (exchange (N := N) u v J) := by
    have h3 (x : I) : Continuous fun σ : I → Spin N => (σ x).val :=
      continuous_subtypeVal.comp (continuous_apply x)
    exact continuous_finsetSum _ fun e _ => continuous_const.mul ((h3 _).inner (h3 _))
  exact isProbabilityMeasure_tilted
    (hc.rexp.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- plateau/affinity.md (2) from the masses and the first comparison. -/
theorem Facts.affinity (h : Facts u v C hJ i j k S f B t) (hN : 2 ≤ N.val) (hf : ∀ x, 0 ≤ f x)
    (ht : 0 < t) :
    ∫ q, (√(ratio (graph u v J hJ) i S f t q) - 1) ^ 2 ∂Path.bridge (graph u v J hJ) i S f ≤
      t ^ 2 / 2 * deficit (gibbs (N := N) (exchange u v J)) i j S f := by
  refine (Slot.root_le hN _ i S hf ht).trans ?_
  rw [h.mass, h.field, level_eq, ← loss_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have h2 : 0 < t / √2 := by positivity
  have h1 := mul_le_mul_of_nonneg_left (h.first x) (inv_nonneg.mpr h2.le)
  rw [inv_mul_cancel_left₀ h2.ne'] at h1
  have h3 := mul_le_mul_of_nonneg_left h1 (hf x)
  linarith

/-- The comparison of the contact with the deficit for one window. -/
theorem Facts.dominated (h : Facts u v C hJ i j k S f B t) (hN : 2 ≤ N.val)
    (hf : ∀ x, 0 ≤ f x) (ht : 0 < t) {a : Fin 4 → I → I → ℝ} (ha : ∀ r x y, 0 < a r x y) :
    t ^ 2 * max 0 (touch (gibbs (N := N) (exchange u v J)) i j S f B -
        50 * t ^ 2 * leak (gibbs (N := N) (exchange u v J)) i j S f B) ^ 2 ≤
      4 * C * deficit (gibbs (N := N) (exchange u v J)) i j S f *
        ∑ x ∈ B, ∑ y ∈ B, spread (gibbs (N := N) (exchange u v J)) i j k S f t a x y := by
  set μ := gibbs (N := N) (exchange u v J)
  set g := graph u v J hJ
  set A := touch μ i j S f B
  set L := leak μ i j S f B
  set D := deficit μ i j S f
  obtain ⟨R, hR, hr⟩ := Slot.exists_ratio_le g i S f t
  have hin : ∀ᵐ q ∂Path.bridge g i S f, Path.Inside q := by
    refine (ae_finsetSum_measure_iff.mpr fun a _ => ae_finsetSum_measure_iff.mpr fun b _ => ?_)
    exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le
      ((Path.trace_inside g a b 1).mono fun q hq => hq.1)) _
  have hSm : Measurable (reading N B) := by
    unfold Path.reading Path.centered
    fun_prop
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ q, Path.Inside q → |reading N B q| ≤ K := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : I → ℝ)) (b := 1)).exists_bound_of_continuousOn
      (show Continuous (reading N B) by unfold Path.reading Path.centered; fun_prop).continuousOn
    exact ⟨K, fun q hq => hK q ⟨hq.1, hq.2⟩⟩
  have : IsFiniteMeasure (Path.bridge g i S f) := by
    have h0 := (Slot.integral_bridge g i S f hN hf (φ := fun _ => (1:ℝ)) measurable_const (M := 1)
      fun q _ => by simp).1
    exact (integrable_const_iff.mp h0).resolve_left one_ne_zero
  -- the signal from below
  have h2 : (t / √2)⁻¹ ^ 4 * (t ^ 2 / 2) ^ 2 = 1 := by
    have : √2 ^ 4 = 4 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
    rw [inv_pow, div_pow, this]
    field_simp
    norm_num
  have hm : t ^ 2 / 2 * (A - 50 * t ^ 2 * L) ≤
      ∫ q, reading N B q * ratio g i S f t q ∂Path.bridge g i S f := by
    rw [h.signal]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have e1 : A - 50 * t ^ 2 * L = ∑ x ∈ B, (touch μ i j S f {x} - 50 * t ^ 2 * leak μ i j S f {x}) := by
      simp only [A, L, touch, leak, Finset.sum_singleton, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [e1]
    refine Finset.sum_le_sum fun x _ => ?_
    have h3 := mul_le_mul_of_nonneg_left (h.fourth x)
      (show 0 ≤ (t / √2)⁻¹ ^ 4 by positivity)
    rwa [← mul_assoc, h2, one_mul] at h3
  -- the second moments
  have hsq := h.square t ht.le le_rfl ![a 1, a 2, a 3] fun r x y => by
    fin_cases r <;> exact ha _ x y
  have hsq0 := h.square 0 le_rfl ht.le ![a 0, a 0, a 0] fun r x y => by
    fin_cases r <;> exact ha _ x y
  have hone : ∀ᵐ q ∂Path.bridge g i S f, ratio g i S f 0 q = 1 := by
    refine (ae_finsetSum_measure_iff.mpr fun a _ => ae_finsetSum_measure_iff.mpr fun b _ => ?_)
    refine Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le
      ((Slot.trace_pos g a b).mono fun q hq => ?_)) _
    have h4 := (Slot.weight_pos g i S f 0 hq).ne'
    have h5 := (Slot.weight_pos g i S f 0 (q := 1) fun _ => zero_lt_one).ne'
    rw [ratio, div_self h4, div_self h5, div_one]
  have hsq0' : ∫ q, reading N B q ^ 2 ∂Path.bridge g i S f =
      ∫ q, reading N B q ^ 2 * ratio g i S f 0 q ∂Path.bridge g i S f :=
    integral_congr_ae (hone.mono fun q hq => by simp only [hq, mul_one])
  have hc := Path.cauchy (μ := Path.bridge g i S f) hSm (Slot.measurable_ratio hN g i S f t)
    (hin.mono fun q hq => hK q hq) (hin.mono fun q hq => hr q hq) h.zero hm
    (h.affinity hN hf ht) (hsq0'.trans_le hsq0) hsq
  have e2 : max 0 (t ^ 2 / 2 * (A - 50 * t ^ 2 * L)) = t ^ 2 / 2 * max 0 (A - 50 * t ^ 2 * L) := by
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
  rw [e2] at hc
  have e3 : C * ∑ x ∈ B, ∑ y ∈ B, spread μ i j k S f t a x y =
      C * (∑ x ∈ B, ∑ y ∈ B, (core μ i j k S f 4 (a 0 x y) 0 x y / a 0 x y ^ 2 +
        (0:ℝ) ^ 2 * core μ i j k S f 4 (a 0 x y) 0 x y / a 0 x y ^ 4 +
          (0:ℝ) ^ 4 * core μ i j k S f 4 (a 0 x y) 0 x y / a 0 x y ^ 6)) +
      C * (∑ x ∈ B, ∑ y ∈ B, (core μ i j k S f 4 (a 1 x y) t x y / a 1 x y ^ 2 +
        t ^ 2 * core μ i j k S f 4 (a 2 x y) t x y / a 2 x y ^ 4 +
          t ^ 4 * core μ i j k S f 4 (a 3 x y) t x y / a 3 x y ^ 6)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun x _ => ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [spread]; ring
  have hc' : (t ^ 2 / 2 * max 0 (A - 50 * t ^ 2 * L)) ^ 2 ≤
      2 * (t ^ 2 / 2 * D) * (C * ∑ x ∈ B, ∑ y ∈ B, spread μ i j k S f t a x y) := by
    rw [e3]; exact hc
  refine le_of_mul_le_mul_left ?_ (show 0 < t ^ 2 / 4 by positivity)
  calc _ = (t ^ 2 / 2 * max 0 (A - 50 * t ^ 2 * L)) ^ 2 := by ring
    _ ≤ _ := hc'
    _ = _ := by ring

/-- The facts on one bridge with one constant for all finite graphs. -/
theorem split_of {C : ℝ} (hC : 0 ≤ C) (hF : ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I]
      (u v : E → I) (J : E → ℝ) (hJ : ∀ e, 0 ≤ J e) (i j k : Fin N), i ≠ j → i ≠ k → j ≠ k →
      ∀ (S : Finset I) (f : I → ℝ), (∀ x, 0 ≤ f x) → ∀ (B : Finset I) (t : ℝ), 0 < t →
        Facts u v C hJ i j k S f B t) : Split N := by
  classical
  refine ⟨4 * C, by positivity, fun I E _ _ u v J hJ i j k hij hik hjk S f hf B t ht a ha => ?_⟩
  have hN : 2 ≤ N.val := by
    by_contra h
    exact hij (Fin.ext (by omega))
  exact (hF I E u v J hJ i j k hij hik hjk S f hf B t ht).dominated hN hf ht ha

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact
