module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Image.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Regular

/-! # Moment estimates on a word containing the origin

Only the signed replacement uses the inverse private probability.
The positive weight on the other letters remains in the integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Image

open Reference MeasureTheory Meet.Reading Meet.Reading.Orbit
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology RealInnerProductSpace Classical ENNReal
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {W : Reader A} {H : Field 2 → ℝ} {V : Field 2 → A → ℝ}
    {κ : ℝ} {p : ℕ} {μ : FieldLaw 2}

def majorant (H : Field 2 → ℝ) (V : Field 2 → A → ℝ) (κ : ℝ) :=
  |H| + κ⁻¹ • Variation V

theorem majorant_nonneg (H : Field 2 → ℝ) (V : Field 2 → A → ℝ) (hκ : 0 < κ) (ω : Field 2) :
    0 ≤ majorant H V κ ω :=
  add_nonneg (abs_nonneg _) (mul_nonneg (inv_pos.mpr hκ).le (variation_nonneg V ω))

theorem variation_lpmem (hV : ∀ b, MemLp (fun ω => V ω b) p μ.toMeasure) :
    MemLp (Variation V) p μ.toMeasure :=
  memLp_finsetSum Finset.univ (f := fun b ω => |V ω b|) fun b _ => (hV b).abs

theorem majorant_mem (hH : MemLp H p μ.toMeasure)
    (hV : ∀ b, MemLp (fun ω => V ω b) p μ.toMeasure) (κ : ℝ) :
    MemLp (majorant H V κ) p μ.toMeasure :=
  hH.abs.add ((variation_lpmem hV).const_smul κ⁻¹)

theorem weight_measurable (W : Reader A) (S : Finset Site) (x : ↥S → A) :
    Measurable (probability W S x) :=
  Finset.measurable_prod _ fun i _ => W.sensor.measurable i.val (x i)

theorem weight_bounds (W : Reader A) (S : Finset Site) (x : ↥S → A) (ω : Field 2) :
    probability W S x ω ∈ Set.Icc (0:ℝ) 1 :=
  let P := Law.array (fun i : ↥S => W.sensor.read ω i.val)
  ⟨(P.positive x).le,P.le_one x⟩

theorem weight_total (W : Reader A) (S : Finset Site) (ω : Field 2) :
    ∑ x, probability W S x ω = 1 :=
  (Law.array (fun i : ↥S => W.sensor.read ω i.val)).total

theorem reading_bound (hκ : 0 < κ) (hb : ∀ ω b, κ ≤ (W.law ω).mass b)
    (H : Field 2 → ℝ) (V : Field 2 → A → ℝ)
    (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A) (ω : Field 2) :
    ‖H ω * probability W S x ω + inserted W V S hs x ω‖ ≤
      probability W S x ω * majorant H V κ ω := by
  let b := x ⟨0,hs⟩
  have h₁ : |V ω b| ≤ Variation V ω :=
    Finset.single_le_sum (f := fun c => |V ω c|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
  have h₂ : |V ω b / (W.law ω).mass b| ≤ κ⁻¹ * Variation V ω := by
    rw [abs_div,abs_of_pos ((W.law ω).positive b),← div_eq_inv_mul]
    exact (div_le_div_of_nonneg_left (abs_nonneg _) hκ (hb ω b)).trans
      (div_le_div_of_nonneg_right h₁ hκ.le)
  rw [inserted_eq,← add_mul,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (weight_bounds W S x ω).1,mul_comm (probability W S x ω)]
  exact mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add le_rfl h₂))
    (weight_bounds W S x ω).1

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {m : ℕ} {Δ a : ℝ} {K : Channel (width m) A} {F : Hilbert q}

theorem word_power (h : Report μ W F H V) (hw : Realizes μ Δ K q W a)
    (hk : K.push q = q) (hp : 1 ≤ p)
    (hκ : 0 < κ) (hb : ∀ ω b, κ ≤ (W.law ω).mass b)
    (hg : MemLp (majorant H V κ) p μ.toMeasure)
    (S : Finset Site) (hs : 0 ∈ S) (x : ↥S → A) :
    entries q S x * ‖(source hk).average S x F‖ ^ p ≤
      ∫ ω, probability W S x ω * majorant H V κ ω ^ p ∂μ.toMeasure := by
  have hn := majorant_nonneg H V hκ
  have hi : Integrable (fun ω => majorant H V κ ω ^ p) μ.toMeasure := by
    simpa only [Real.norm_of_nonneg (hn _)] using hg.integrable_norm_pow'
  have h₁ := hg.integrable (by exact_mod_cast hp)
  have hw₁ := weight_measurable W S x
  have hw₂ := weight_bounds W S x
  refine weighted_power hw₁ hw₂ h₁ hn hi ((source hk).positive S x) ?_ ?_
  · rw [← hw.draw,Reference.Sensor.draw_entries]
    rfl
  rw [← Real.norm_of_nonneg ((source hk).positive S x).le,← norm_mul,
    (source hk).weighted_average]
  change ‖⟪(Hilbert.tests q).word S x,F⟫‖ ≤ _
  rw [h S hs x]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (weighted_integrable hw₁ hw₂ h₁) (.of_forall (reading_bound hκ hb H V S hs x)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Image
end
