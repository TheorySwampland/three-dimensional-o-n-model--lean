module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Order
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Tactic.Linarith

/-! An operator of one side of a product, turned into a nonnegative kernel by a
change of sign that depends on both sides, still commutes with every nonnegative
symmetric operator of the other side. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Collar
  (positive positive_smul positive_closed)
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product
  (cut cut_ae)
open MeasureTheory Set
open scoped InnerProductSpace ENNReal symmDiff

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}

local notation "L" => Lp ℂ 2 μ

/-- The function p bounds the real function q up to its sign. -/
def Dominates (p q : L) : Prop := p + q ∈ positive μ ∧ p - q ∈ positive μ

theorem Dominates.self {x : L} (hx : x ∈ positive μ) : Dominates x x :=
  ⟨positive_add hx hx, by rw [sub_self]; exact positive_zero⟩

theorem Dominates.map {p q : L} (h : Dominates p q) {T : L →L[ℂ] L} (hT : Keeps T) :
    Dominates (T p) (T q) :=
  ⟨by rw [← map_add]; exact hT _ h.1, by rw [← map_sub]; exact hT _ h.2⟩

theorem dominates_iff {p q : L} : Dominates p q ↔
    ∀ᵐ z ∂μ, |(q z).re| ≤ (p z).re ∧ (p z).im = 0 ∧ (q z).im = 0 := by
  constructor
  · rintro ⟨h₁, h₂⟩
    filter_upwards [h₁, h₂, Lp.coeFn_add p q, Lp.coeFn_sub p q] with z h₁ h₂ e₁ e₂
    rw [e₁, Pi.add_apply, Complex.add_re, Complex.add_im] at h₁
    rw [e₂, Pi.sub_apply, Complex.sub_re, Complex.sub_im] at h₂
    exact ⟨abs_le.mpr ⟨by linarith [h₁.1], by linarith [h₂.1]⟩, by linarith [h₁.2, h₂.2],
      by linarith [h₁.2, h₂.2]⟩
  · intro h
    constructor
    · filter_upwards [h, Lp.coeFn_add p q] with z h e
      rw [e, Pi.add_apply, Complex.add_re, Complex.add_im, h.2.1, h.2.2, add_zero]
      exact ⟨by linarith [(abs_le.mp h.1).1], rfl⟩
    · filter_upwards [h, Lp.coeFn_sub p q] with z h e
      rw [e, Pi.sub_apply, Complex.sub_re, Complex.sub_im, h.2.1, h.2.2, sub_zero]
      exact ⟨by linarith [(abs_le.mp h.1).2], rfl⟩

theorem sign_ae (s : Set X) (hs : MeasurableSet s) (x : L) :
    ∀ᵐ z ∂μ, (z ∈ s → sign s hs x z = x z) ∧ (z ∉ s → sign s hs x z = -x z) := by
  filter_upwards [cut_ae μ s hs x, cut_ae μ sᶜ hs.compl x,
    Lp.coeFn_sub (cut μ s hs x) (cut μ sᶜ hs.compl x)] with z h₁ h₂ h
  have he : sign s hs x z = s.indicator (⇑x) z - sᶜ.indicator (⇑x) z := h.trans (by rw [Pi.sub_apply, h₁, h₂])
  constructor <;> intro hz <;> rw [he] <;> simp [hz]

theorem Dominates.sign {p q : L} (h : Dominates p q) (s : Set X) (hs : MeasurableSet s) :
    Dominates p (sign s hs q) := by
  rw [dominates_iff] at h ⊢
  filter_upwards [h, sign_ae s hs q] with z hz h
  by_cases hm : z ∈ s
  · rwa [h.1 hm]
  · rw [h.2 hm, Complex.neg_re, Complex.neg_im, abs_neg, neg_eq_zero]
    exact hz

/-- Finite unions of rectangles, with a finite partition on the second side. -/
def Grid (a : X → Y) (b : X → Z) (W : Set X) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (q : Z → K) (E : K → Set Y), (∀ k, MeasurableSet (q ⁻¹' {k})) ∧
    (∀ k, MeasurableSet (E k)) ∧ W = {x | a x ∈ E (q (b x))}

variable {a : X → Y} {b : X → Z}

theorem Grid.measurable {W : Set X} (h : Grid a b W) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet W := by
  obtain ⟨K, _, q, E, hq, hE, rfl⟩ := h
  rw [show {x | a x ∈ E (q (b x))} = ⋃ k, b ⁻¹' (q ⁻¹' {k}) ∩ a ⁻¹' E k by ext x; simp]
  exact .iUnion fun k => (hb (hq k)).inter (ha (hE k))

omit [MeasurableSpace X] in
private theorem grid_ring (a : X → Y) (b : X → Z) : IsSetRing {W | Grid a b W} := by
  have hj {K K' : Type} [Fintype K] [Fintype K'] {q : Z → K} {q' : Z → K'}
      (hq : ∀ k, MeasurableSet (q ⁻¹' {k})) (hq' : ∀ k, MeasurableSet (q' ⁻¹' {k})) (k : K × K') :
      MeasurableSet ((fun z => (q z, q' z)) ⁻¹' {k}) := by
    rw [show (fun z => (q z, q' z)) ⁻¹' {k} = q ⁻¹' {k.1} ∩ q' ⁻¹' {k.2} by ext z; simp [Prod.ext_iff]]
    exact (hq _).inter (hq' _)
  refine ⟨⟨Unit, inferInstance, fun _ => (), fun _ => ∅, fun _ => .const _, fun _ => .empty, by simp⟩, ?_, ?_⟩
  · rintro _ _ ⟨K, _, q, E, hq, hE, rfl⟩ ⟨K', _, q', E', hq', hE', rfl⟩
    exact ⟨K × K', inferInstance, fun z => (q z, q' z), fun k => E k.1 ∪ E' k.2, hj hq hq',
      fun k => (hE _).union (hE' _), rfl⟩
  · rintro _ _ ⟨K, _, q, E, hq, hE, rfl⟩ ⟨K', _, q', E', hq', hE', rfl⟩
    exact ⟨K × K', inferInstance, fun z => (q z, q' z), fun k => E k.1 \ E' k.2, hj hq hq',
      fun k => (hE _).diff (hE' _), rfl⟩

private theorem Grid.dominates (ha : Measurable a) (hb : Measurable b) {B : L →L[ℂ] L} {p y : L}
    (hc : ∀ F hF, Commute B (cut μ (b ⁻¹' F) (hb hF)))
    (hE : ∀ E hE, Dominates p (B (sign (a ⁻¹' E) (ha hE) y))) {W : Set X} (h : Grid a b W) :
    Dominates p (B (sign W (h.measurable ha hb) y)) := by
  have hm := h.measurable ha hb
  obtain ⟨K, _, q, E, hq, hEm, rfl⟩ := h
  have hk (k : K) : cut μ _ (hb (hq k)) (B (sign _ hm y)) =
      cut μ _ (hb (hq k)) (B (sign _ (ha (hEm k)) y)) := by
    have e (v : L) : cut μ _ (hb (hq k)) (B v) = B (cut μ _ (hb (hq k)) v) :=
      (DFunLike.congr_fun (hc _ (hq k)).eq v).symm
    rw [e, e]
    congr 1
    apply Lp.ext
    filter_upwards [cut_ae μ _ (hb (hq k)) (sign _ hm y), cut_ae μ _ (hb (hq k)) (sign _ (ha (hEm k)) y),
      sign_ae _ hm y, sign_ae _ (ha (hEm k)) y] with z h₁ h₂ h₃ h₄
    rw [h₁, h₂]
    by_cases hz : z ∈ b ⁻¹' (q ⁻¹' {k})
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      have hz' : q (b z) = k := hz
      by_cases hw : a z ∈ E k
      · rw [h₃.1 (by rwa [hz']), h₄.1 hw]
      · rw [h₃.2 (by rwa [hz']), h₄.2 hw]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [dominates_iff]
  filter_upwards [ae_all_iff.mpr fun k => dominates_iff.mp (hE _ (hEm k)),
    ae_all_iff.mpr fun k => cut_ae μ _ (hb (hq k)) (B (sign _ hm y)),
    ae_all_iff.mpr fun k => cut_ae μ _ (hb (hq k)) (B (sign _ (ha (hEm k)) y))] with z h₁ h₂ h₃
  have hz : z ∈ b ⁻¹' (q ⁻¹' {q (b z)}) := rfl
  have h₂ := h₂ (q (b z))
  rw [hk, h₃ (q (b z)), indicator_of_mem hz, indicator_of_mem hz] at h₂
  rw [← h₂]
  exact h₁ (q (b z))

private theorem grid_generates (hg : ‹MeasurableSpace X› ≤ .comap a ‹_› ⊔ .comap b ‹_›)
    (ha : Measurable a) (hb : Measurable b) :
    ‹MeasurableSpace X› = MeasurableSpace.generateFrom {W | Grid a b W} := by
  classical
  apply le_antisymm
  · refine hg.trans (sup_le ?_ ?_)
    · rintro _ ⟨E, hE, rfl⟩
      exact .basic _ ⟨Unit, inferInstance, fun _ => (), fun _ => E, fun _ => .const _, fun _ => hE, rfl⟩
    · rintro _ ⟨F, hF, rfl⟩
      refine .basic _ ⟨Bool, inferInstance, fun z => decide (z ∈ F), fun k => if k then univ else ∅,
        fun k => ?_, fun k => ?_, ?_⟩
      · cases k
        · rw [show (fun z => decide (z ∈ F)) ⁻¹' {false} = Fᶜ by ext z; simp]
          exact hF.compl
        · rw [show (fun z => decide (z ∈ F)) ⁻¹' {true} = F by ext z; simp]
          exact hF
      · cases k <;> simp
      · ext x
        by_cases h : b x ∈ F <;> simp [h]
  · exact MeasurableSpace.generateFrom_le fun W h => h.measurable ha hb

variable [IsFiniteMeasure μ]

/-- Every change of sign is a limit of changes of sign of the grid. -/
private theorem grid_dense (hg : ‹MeasurableSpace X› ≤ .comap a ‹_› ⊔ .comap b ‹_›)
    (ha : Measurable a) (hb : Measurable b) (s : Set X) (hs : MeasurableSet s) (y : L) :
    sign s hs y ∈ closure {v | ∃ W, ∃ h : Grid a b W, v = sign W (h.measurable ha hb) y} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := (Lp.memLp y).eLpNorm_indicator_le one_le_two ENNReal.ofNat_ne_top
    (ε := ENNReal.ofReal (ε/4)) (ENNReal.ofReal_pos.mpr (by linarith))
  obtain ⟨W, hW, hn⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ) (grid_ring a b)
    ⟨{univ}, countable_singleton _, by
      rintro _ rfl
      exact ⟨Unit, inferInstance, fun _ => (), fun _ => univ, fun _ => .const _, fun _ => .univ, by simp⟩,
      by simp⟩ (grid_generates hg ha hb) hs hδ
  have hm := Grid.measurable hW ha hb
  refine ⟨_, ⟨W, hW, rfl⟩, ?_⟩
  have hsm : MeasurableSet (W ∆ s) := hm.symmDiff hs
  have he : sign s hs y - sign W hm y = cut μ _ hsm (sign s hs y) + cut μ _ hsm (sign s hs y) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (sign s hs y) (sign W hm y),
      Lp.coeFn_add (cut μ _ hsm (sign s hs y)) (cut μ _ hsm (sign s hs y)),
      cut_ae μ _ hsm (sign s hs y), sign_ae s hs y, sign_ae W hm y] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.sub_apply, Pi.add_apply, h₃]
    by_cases hz : z ∈ s <;> by_cases hw : z ∈ W
    · rw [indicator_of_notMem (by simp [mem_symmDiff, hz, hw]), h₄.1 hz, h₅.1 hw, sub_self, add_zero]
    · rw [indicator_of_mem (by simp [mem_symmDiff, hz, hw]), h₄.1 hz, h₅.2 hw, sub_neg_eq_add]
    · rw [indicator_of_mem (by simp [mem_symmDiff, hz, hw]), h₄.2 hz, h₅.1 hw, sub_eq_add_neg]
    · rw [indicator_of_notMem (by simp [mem_symmDiff, hz, hw]), h₄.2 hz, h₅.2 hw, sub_self, add_zero]
  have hb' : ‖cut μ _ hsm (sign s hs y)‖ ≤ ε / 4 := by
    rw [Lp.norm_def (cut μ _ hsm (sign s hs y))]
    refine ENNReal.toReal_le_of_le_ofReal (by linarith) (le_trans ?_ (hd _ hsm.nullMeasurableSet hn.le))
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
    filter_upwards [cut_ae μ _ hsm (sign s hs y), sign_ae s hs y] with z h₁ h₂
    rw [h₁]
    by_cases hz : z ∈ W ∆ s
    · rw [indicator_of_mem hz, indicator_of_mem hz]
      by_cases hz : z ∈ s
      · rw [h₂.1 hz]
      · rw [h₂.2 hz, norm_neg]
    · rw [indicator_of_notMem hz, indicator_of_notMem hz]
  rw [dist_eq_norm, he]
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- A nonnegative symmetric kernel obtained from an operator A of the first side by a
change of sign commutes with the nonnegative symmetric operators of the second side. -/
theorem Keeps.cross (hg : ‹MeasurableSpace X› ≤ .comap a ‹_› ⊔ .comap b ‹_›)
    (ha : Measurable a) (hb : Measurable b) {A T : L →L[ℂ] L} {s : Set X} {hs : MeasurableSet s}
    (hT : Keeps T) (hTs : T.adjoint = T) (hTa : ∀ E hE, Commute T (cut μ (a ⁻¹' E) (ha hE)))
    (hA : ∀ F hF, Commute A (cut μ (b ⁻¹' F) (hb hF))) (hAT : Commute A T)
    (hQ : Keeps (sign s hs * A * sign s hs)) (hQs : A.adjoint = A) :
    Commute (sign s hs * A * sign s hs) T := by
  set Q := sign s hs * A * sign s hs with hQe
  have hu (v : L) : sign s hs (sign s hs v) = v := DFunLike.congr_fun (sign_square s hs) v
  have hAe (v : L) : A v = sign s hs (Q (sign s hs v)) := by
    change _ = sign s hs (sign s hs (A (sign s hs (sign s hs v))))
    rw [hu, hu]
  have hsum : Keeps (T * Q - Q * T) := by
    intro x hx
    have hp (E : Set Y) (hE : MeasurableSet E) :
        Dominates (T (Q x)) (A (sign (a ⁻¹' E) (ha hE) (T x))) := by
      have hc : sign (a ⁻¹' E) (ha hE) (T x) = T (sign (a ⁻¹' E) (ha hE) x) := by
        have h₁ : cut μ _ (ha hE) (T x) = T (cut μ _ (ha hE) x) :=
          (DFunLike.congr_fun (hTa E hE).eq x).symm
        have h₂ : cut μ _ (ha hE).compl (T x) = T (cut μ _ (ha hE).compl x) :=
          (DFunLike.congr_fun (hTa Eᶜ hE.compl).eq x).symm
        change cut μ _ (ha hE) (T x) - cut μ _ (ha hE).compl (T x) =
          T (cut μ _ (ha hE) x - cut μ _ (ha hE).compl x)
        rw [h₁, h₂, map_sub]
      have h₃ : A (T (sign (a ⁻¹' E) (ha hE) x)) = T (A (sign (a ⁻¹' E) (ha hE) x)) :=
        DFunLike.congr_fun hAT.eq _
      rw [hc, h₃, hAe]
      exact ((((Dominates.self hx).sign _ _).sign _ _).map hQ).sign _ _ |>.map hT
    have hl : Dominates (T (Q x)) (A (sign s hs (T x))) := by
      have hcl : IsClosed {v : L | Dominates (T (Q x)) (A v)} :=
        (positive_closed.preimage (continuous_const.add A.continuous)).inter
          (positive_closed.preimage (continuous_const.sub A.continuous))
      refine closure_minimal ?_ hcl (grid_dense hg ha hb s hs (T x))
      rintro _ ⟨W, hW, rfl⟩
      exact hW.dominates ha hb hA hp
    exact (hl.sign s hs).2
  have hadj : (T * Q - Q * T).adjoint = -(T * Q - Q * T) := by
    have hm (M N : L →L[ℂ] L) : (M * N).adjoint = N.adjoint * M.adjoint :=
      ContinuousLinearMap.adjoint_comp M N
    have hq : Q.adjoint = Q := by
      rw [hQe, hm, hm, sign_adjoint, hQs, mul_assoc]
    rw [map_sub, hm T, hm Q, hq, hTs, neg_sub]
  have hz : T * Q - Q * T = 0 := zero_of_positive fun x hx =>
    zero_of_both (hsum x hx) (by
      have h := hsum.adjoint x hx
      rwa [hadj] at h)
  exact (sub_eq_zero.mp hz).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
