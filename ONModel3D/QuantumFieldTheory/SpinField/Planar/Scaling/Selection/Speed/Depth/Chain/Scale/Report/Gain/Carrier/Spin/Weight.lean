module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Translate.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Marginal
import Mathlib.Tactic.Positivity

/-! A letter vector read from a function of the hidden sample and from a
signed change of the private probabilities at the origin. All pairings
with finite words are integrals over the hidden sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open MeasureTheory Reference Finset StatisticalMechanics
open Meet.Reading (Hilbert event measurable_event project)
open Meet.Restart.Layer (translate event_translate)
open scoped Classical RealInnerProductSpace

variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A]

def prob (U : Sensor Ω A) (S : Finset Site) (x : ↥S → A) (ω : Ω) : ℝ :=
  ∏ i : ↥S, (U.read ω i.val).mass (x i)

theorem prob_nonneg (U : Sensor Ω A) (S : Finset Site) (x : ↥S → A) (ω : Ω) : 0 ≤ prob U S x ω :=
  prod_nonneg fun i _ => ((U.read ω i.val).positive (x i)).le

theorem prob_le (U : Sensor Ω A) (S : Finset Site) (x : ↥S → A) (ω : Ω) : prob U S x ω ≤ 1 :=
  prod_le_one₀ (fun i _ => ((U.read ω i.val).positive (x i)).le) fun i _ => (U.read ω i.val).le_one _

theorem prob_measurable (U : Sensor Ω A) (S : Finset Site) (x : ↥S → A) : Measurable (prob U S x) :=
  measurable_prod _ fun i _ => U.measurable i.val (x i)

/-- Bounded inputs with vanishing total change. -/
structure Inputs (X : Ω → ℝ) (V : Ω → A → ℝ) (B : ℝ) : Prop where
  value : Measurable X
  change : ∀ a, Measurable fun ω => V ω a
  bounded : ∀ ω, |X ω| ≤ B
  bounded' : ∀ ω a, |V ω a| ≤ B
  zero : ∀ ω, ∑ a, V ω a = 0

/-- The change of the private probability at one site, relative to its
own probability. -/
def mark (U : Sensor Ω A) (V : Ω → A → ℝ) (S : Finset Site) (x : ↥S → A) (u : Site) (ω : Ω) : ℝ :=
  if h : u ∈ S then V ω (x ⟨u,h⟩)/(U.read ω u).mass (x ⟨u,h⟩) else 0

theorem mark_measurable (U : Sensor Ω A) {V : Ω → A → ℝ} (hV : ∀ a, Measurable fun ω => V ω a)
    (S : Finset Site) (x : ↥S → A) (u : Site) : Measurable (mark U V S x u) := by
  unfold mark
  split_ifs with h
  · exact (hV _).div (U.measurable _ _)
  · exact measurable_const

theorem mark_bound (U : Sensor Ω A) {V : Ω → A → ℝ} {B : ℝ} (hV : ∀ ω a, |V ω a| ≤ B) (hB : 0 ≤ B)
    (S : Finset Site) (x : ↥S → A) (u : Site) (ω : Ω) : |mark U V S x u ω*prob U S x ω| ≤ B := by
  unfold mark
  split_ifs with h
  · have hp := (U.read ω u).positive (x ⟨u,h⟩)
    have he : prob U S x ω = (U.read ω u).mass (x ⟨u,h⟩)*
        ∏ i ∈ univ.erase (⟨u,h⟩ : ↥S), (U.read ω i.val).mass (x i) :=
      (mul_prod_erase univ (fun i : ↥S => (U.read ω i.val).mass (x i))
        (mem_univ (⟨u,h⟩ : ↥S))).symm
    rw [he,← mul_assoc,div_mul_cancel₀ _ hp.ne',abs_mul]
    refine (mul_le_mul (hV _ _) ?_ (abs_nonneg _) hB).trans_eq (mul_one B)
    rw [abs_of_nonneg (prod_nonneg fun i _ => ((U.read ω i.val).positive (x i)).le)]
    exact prod_le_one₀ (fun i _ => ((U.read ω i.val).positive (x i)).le)
      fun i _ => (U.read ω i.val).le_one _
  · rwa [zero_mul,abs_zero]

def score (U : Sensor Ω A) (X : Ω → ℝ) (V : Ω → A → ℝ) (S : Finset Site) (x : ↥S → A) (ω : Ω) : ℝ :=
  (X ω+mark U V S x 0 ω)*prob U S x ω

variable {U : Sensor Ω A} {X : Ω → ℝ} {V : Ω → A → ℝ} {B : ℝ} {μ : ProbabilityMeasure Ω}

theorem Inputs.nonneg (h : Inputs X V B) (ω : Ω) : 0 ≤ B := (abs_nonneg _).trans (h.bounded ω)

theorem Inputs.score_measurable (h : Inputs X V B) (S : Finset Site) (x : ↥S → A) :
    Measurable (score U X V S x) :=
  (h.value.add (mark_measurable U h.change S x 0)).mul (prob_measurable U S x)

theorem Inputs.score_bound (h : Inputs X V B) (S : Finset Site) (x : ↥S → A) (ω : Ω) :
    |score U X V S x ω| ≤ 2*B := by
  have hB := h.nonneg ω
  rw [score,add_mul,two_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ (mark_bound U h.bounded' hB S x 0 ω))
  rw [abs_mul,abs_of_nonneg (prob_nonneg U S x ω)]
  exact (mul_le_mul (h.bounded ω) (prob_le U S x ω) (prob_nonneg U S x ω) hB).trans_eq (mul_one B)

theorem Inputs.score_integrable (h : Inputs X V B) (S : Finset Site) (x : ↥S → A) :
    Integrable (score U X V S x) μ.toMeasure :=
  (integrable_const (2*B)).mono' (h.score_measurable S x).aestronglyMeasurable
    (.of_forall (h.score_bound S x))

variable [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}

/-- The letter vector represents the two inputs on all finite words. -/
def Reads (U : Sensor Ω A) (μ : ProbabilityMeasure Ω) (F : Hilbert q) (X : Ω → ℝ)
    (V : Ω → A → ℝ) : Prop :=
  ∀ (S : Finset Site) (x : ↥S → A),
    ⟪(Hilbert.tests q).word S x,F⟫ = ∫ ω, score U X V S x ω ∂μ.toMeasure

theorem Reads.unique {F G : Hilbert q} (hF : Reads U μ F X V) (hG : Reads U μ G X V)
    (hp : ∀ S x, 0 < entries q S x) : F = G :=
  word_ext hp fun S x => (hF S x).trans (hG S x).symm

/-- A translation of the letters acts on the hidden sample. The marked
site moves with it. -/
theorem Reads.translate {F : Hilbert q} (hF : Reads U μ F X V) (h : Inputs X V B)
    (hq : Homogeneous q) {T : Site → Ω → Ω}
    (hT : ∀ u, MeasurePreserving (T u) μ.toMeasure μ.toMeasure)
    (hU : ∀ u ω i, U.read (T u ω) i = U.read ω (u+i)) (u : Site) (S : Finset Site) (x : ↥S → A) :
    ⟪(Hilbert.tests q).word S x,Meet.Restart.Layer.translate hq u F⟫ =
      ∫ ω, (X (T u ω)+mark U (fun ω => V (T u ω)) S x u ω)*prob U S x ω ∂μ.toMeasure := by
  let Z := move (-u) S
  let y := x ∘ (moveIndex (-u) S).symm
  have hy (i : ↥S) : y (moveIndex (-u) S i) = x i :=
    congrArg x ((moveIndex (-u) S).symm_apply_apply i)
  have hpoint (ω : Ω) : score U X V Z y (T u ω) =
      (X (T u ω)+mark U (fun ω => V (T u ω)) S x u ω)*prob U S x ω := by
    have h₁ : prob U Z y (T u ω) = prob U S x ω := by
      symm
      refine Fintype.prod_equiv (moveIndex (-u) S) _ _ fun i => ?_
      rw [hy,hU]
      congr 2
      exact (add_neg_cancel_left u i.val).symm
    have hm : 0 ∈ Z ↔ u ∈ S := by simpa using mem_move (-u) u (Λ := S)
    rw [score,h₁]
    congr 2
    unfold mark
    by_cases hu : u ∈ S
    · rw [dite_eq_left hu,dite_eq_left (hm.mpr hu)]
      have he : (⟨0,hm.mpr hu⟩ : ↥Z) = moveIndex (-u) S ⟨u,hu⟩ :=
        Subtype.ext (neg_add_cancel u).symm
      rw [he,hy,hU,add_zero]
    · rw [dite_eq_right hu,dite_eq_right (mt hm.mp hu)]
  refine (L2.inner_indicatorConstLp_one (measurable_event S x) (measure_ne_top _ _)
    (Meet.Restart.Layer.translate hq u F)).trans ?_
  rw [event_translate hq]
  refine (L2.inner_indicatorConstLp_one (measurable_event Z y)
    (measure_ne_top _ _) F).symm.trans ((hF Z y).trans ?_)
  conv_lhs => rw [← (hT u).map_eq]
  rw [integral_map (hT u).measurable.aemeasurable (by
    rw [(hT u).map_eq]
    exact (h.score_measurable Z y).aestronglyMeasurable)]
  exact integral_congr_ae (.of_forall hpoint)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
