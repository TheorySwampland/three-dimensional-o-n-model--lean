module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Draw.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Partition
import Mathlib.Tactic.Ring

/-! Private reconstructions on the single tiles give one on every finite
family of tiles. The letters of different tiles are independent, and
the error of the family is at most the sum of the errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw

open MeasureTheory Finset StatisticalMechanics.FixedCenter.Five
open UniqueCFT.Report (Law)
open Recovery.Letter.Channel (Decoder)
open Recovery.Letter.Quantize (weight integrable_weight total)

variable {A E I B C K : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace E] [Fintype I] {π : Measure E} [IsProbabilityMeasure π]

/-- The distance between the reconstructed letter and the density of the
Gaussian table with means F. -/
def loss (D : Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume)) (p : Law A)
    (F : E → I × Fin 2 → ℝ) : ℝ :=
  ∫ x, |D.weight x * p.mass (D.word x) - weight F x| ∂π.prod volume

omit [MeasurableSingletonClass A] [IsProbabilityMeasure π] in
theorem loss_nonneg (D : Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume)) (p : Law A)
    (F : E → I × Fin 2 → ℝ) : 0 ≤ loss D p F := integral_nonneg fun _ => abs_nonneg _

omit [IsProbabilityMeasure π] in
theorem filled_integrable (D : Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume)) (f : A → ℝ) :
    Integrable (fun x => D.weight x * f (D.word x)) (π.prod volume) :=
  (Decoder.decompose D.word D.measurable D.integrable f).1

omit [IsProbabilityMeasure π] in
theorem filled_total (D : Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume)) (p : Law A) :
    (∫ x, |D.weight x * p.mass (D.word x)| ∂π.prod volume) = 1 := by
  rw [← p.total,← D.balance p.mass]
  refine integral_congr_ae (D.positive.mono fun x hx => ?_)
  exact abs_of_pos (mul_pos hx (p.positive _))

theorem weight_total {F : E → I × Fin 2 → ℝ} (hF : Measurable F) :
    (∫ x, |weight F x| ∂π.prod volume) = 1 := by
  rw [← total π hF]
  exact integral_congr_ae (.of_forall fun x => abs_of_nonneg (Heat.pdf_nonneg _ _ _))

variable [Fintype B] [Fintype C] [DecidableEq C] [Fintype K]

def power (D : B → Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume)) (e : B ≃ C)
    (ι : K ≃ B × I) : Decoder (C → A) ((B → E) × (K × Fin 2 → ℝ))
      ((Measure.pi fun _ : B => π).prod volume) where
  word p c := (D (e.symm c)).word (separate ι p (e.symm c))
  measurable := Measurable.of_eval fun c => (D (e.symm c)).measurable.comp
    ((measurable_pi_apply _).comp (separate_preserving ι π).measurable)
  weight p := ∏ b, (D b).weight (separate ι p b)
  integrable := (separate_preserving ι π).integrable_comp_of_integrable
    (Integrable.fintype_prod_dep fun b => (D b).integrable)
  positive := by
    have h : ∀ᵐ x ∂Measure.pi fun _ : B => π.prod (volume : Measure (I × Fin 2 → ℝ)),
        ∀ b, 0 < (D b).weight (x b) := ae_all_iff.mpr fun b =>
      (Measure.quasiMeasurePreserving_eval (fun _ : B => π.prod
        (volume : Measure (I × Fin 2 → ℝ))) b).ae (D b).positive
    exact ((separate_preserving ι π).quasiMeasurePreserving.ae h).mono fun p hp =>
      prod_pos fun b _ => hp b
  unit := by
    intro w
    let S (b : B) := (D b).word ⁻¹' {w (e b)}
    have hS (b : B) : MeasurableSet (S b) := (D b).measurable (measurableSet_singleton _)
    let f (b : B) (x : E × (I × Fin 2 → ℝ)) := (S b).indicator (D b).weight x
    have hw : MeasurableSet ((fun p : (B → E) × (K × Fin 2 → ℝ) => fun c =>
        (D (e.symm c)).word (separate ι p (e.symm c))) ⁻¹' {w}) :=
      (Measurable.of_eval fun c => (D (e.symm c)).measurable.comp
        ((measurable_pi_apply _).comp (separate_preserving ι π).measurable))
        (measurableSet_singleton w)
    rw [← integral_indicator hw]
    have he (p : (B → E) × (K × Fin 2 → ℝ)) :
        ((fun p : (B → E) × (K × Fin 2 → ℝ) => fun c =>
          (D (e.symm c)).word (separate ι p (e.symm c))) ⁻¹' {w}).indicator
            (fun p => ∏ b, (D b).weight (separate ι p b)) p =
          (fun x : B → E × (I × Fin 2 → ℝ) => ∏ b, f b (x b)) (separate ι p) := by
      by_cases hp : ∀ b, separate ι p b ∈ S b
      · rw [Set.indicator_of_mem]
        · exact prod_congr rfl fun b _ => (Set.indicator_of_mem (hp b) _).symm
        · refine funext fun c => ?_
          exact (hp (e.symm c)).trans (congrArg w (e.apply_symm_apply c))
      · rw [Set.indicator_of_notMem]
        · push Not at hp
          obtain ⟨b,hb⟩ := hp
          exact (prod_eq_zero (mem_univ b) (Set.indicator_of_notMem hb _)).symm
        · refine fun h => hp fun b => ?_
          have := congrFun h (e b)
          simp only [e.symm_apply_apply] at this
          exact this
    have hf (b : B) : Integrable (f b) (π.prod volume) := (D b).integrable.indicator (hS b)
    calc
      _ = ∫ p, (fun x : B → E × (I × Fin 2 → ℝ) => ∏ b, f b (x b)) (separate ι p)
          ∂(Measure.pi fun _ : B => π).prod volume := integral_congr_ae (.of_forall he)
      _ = ∫ x, ∏ b, f b (x b) ∂Measure.pi fun _ : B => π.prod volume := by
        rw [← (separate_preserving ι π).map_eq]
        refine (integral_map (φ := separate ι)
          (f := fun x : B → E × (I × Fin 2 → ℝ) => ∏ b, f b (x b))
          (separate_preserving ι π).measurable.aemeasurable ?_).symm
        rw [(separate_preserving ι π).map_eq]
        exact (Integrable.fintype_prod_dep hf).aestronglyMeasurable
      _ = ∏ b, ∫ x, f b x ∂π.prod volume := integral_fintype_prod_eq_prod f
      _ = 1 := prod_eq_one fun b _ => (integral_indicator (hS b)).trans ((D b).unit _)

theorem power_loss (D : B → Decoder A (E × (I × Fin 2 → ℝ)) (π.prod volume)) (e : B ≃ C)
    (ι : K ≃ B × I) (p : C → Law A) {F : B → E → I × Fin 2 → ℝ} (hF : ∀ b, Measurable (F b)) :
    (∫ x, |(power D e ι).weight x * (Law.array p).mass ((power D e ι).word x) -
      Heat.pdf 1 (fun k : K × Fin 2 => F (ι k.1).1 (x.1 (ι k.1).1) ((ι k.1).2,k.2)) x.2|
        ∂(Measure.pi fun _ : B => π).prod volume) ≤ ∑ b, loss (D b) (p (e b)) (F b) := by
  let f (b : B) (x : E × (I × Fin 2 → ℝ)) := (D b).weight x * (p (e b)).mass ((D b).word x)
  let g (b : B) (x : E × (I × Fin 2 → ℝ)) := weight (F b) x
  have hf (b : B) : Integrable (f b) (π.prod volume) := filled_integrable (D b) (p (e b)).mass
  have hg (b : B) : Integrable (g b) (π.prod volume) := integrable_weight π (hF b)
  have he (x : (B → E) × (K × Fin 2 → ℝ)) :
      |(power D e ι).weight x * (Law.array p).mass ((power D e ι).word x) -
        Heat.pdf 1 (fun k : K × Fin 2 => F (ι k.1).1 (x.1 (ι k.1).1) ((ι k.1).2,k.2)) x.2| =
      (fun y : B → E × (I × Fin 2 → ℝ) => |(∏ b, f b (y b)) - ∏ b, g b (y b)|) (separate ι x) := by
    refine congrArg abs (congrArg₂ (· - ·) ?_ ?_)
    · change (∏ b, (D b).weight (separate ι x b)) *
        (∏ c, (p c).mass ((D (e.symm c)).word (separate ι x (e.symm c)))) = _
      rw [← e.prod_comp fun c => (p c).mass ((D (e.symm c)).word (separate ι x (e.symm c))),
        ← prod_mul_distrib]
      exact prod_congr rfl fun b _ => by rw [e.symm_apply_apply]
    · unfold Heat.pdf
      rw [Fintype.prod_prod_type,← ι.symm.prod_comp,Fintype.prod_prod_type]
      refine prod_congr rfl fun b _ => ?_
      simp only [ι.apply_symm_apply]
      exact (Fintype.prod_prod_type fun k : I × Fin 2 => ProbabilityTheory.gaussianPDFReal
        (F b (x.1 b) k) (1 ^ 2 : ℝ).toNNReal (x.2 (ι.symm (b,k.1),k.2))).symm
  have hi : Integrable (fun y : B → E × (I × Fin 2 → ℝ) => |(∏ b, f b (y b)) - ∏ b, g b (y b)|)
      (Measure.pi fun _ : B => π.prod volume) :=
    ((Integrable.fintype_prod_dep hf).sub (Integrable.fintype_prod_dep hg)).abs
  calc
    _ = ∫ x, (fun y : B → E × (I × Fin 2 → ℝ) => |(∏ b, f b (y b)) - ∏ b, g b (y b)|)
        (separate ι x) ∂(Measure.pi fun _ : B => π).prod volume :=
      integral_congr_ae (.of_forall he)
    _ = ∫ y, |(∏ b, f b (y b)) - ∏ b, g b (y b)| ∂Measure.pi fun _ : B => π.prod volume := by
      rw [← (separate_preserving ι π).map_eq] at hi ⊢
      exact (integral_map (separate_preserving ι π).measurable.aemeasurable
        hi.aestronglyMeasurable).symm
    _ ≤ _ := product_distance hf hg (fun b => (filled_total (D b) (p (e b))).le)
      fun b => (weight_total (hF b)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Draw
end
