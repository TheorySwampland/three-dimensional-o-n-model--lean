module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Alignment

/-! Finite identities on the terminal function. The unweighted
one identifies the terminal law. The weighted one suffices on the
same sequence of initial boxes for a single bounded root reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory Filter
open Stress.Fixed.Gap.Report (Test)
open UniqueCFT.Report (Law)
open Letter (Word)
open scoped Function

variable {A H : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {r N k : ℕ} {B : ℝ} {f : Word H k → ℝ}
    (K : Site → Word H r → Law A) (q : Measure (Site → H)) (p : Measure (Site → A))

def Output : Prop :=
  ∀ᶠ N in atTop, ∀ v : Word A N, p.real {z | window (box N) z = v} =
    ∑ w, q.real {x | window (box (combine N r)) x = w} * (transition K w).mass v

def Predicts (f : Word H k → ℝ) (G : (Site → A) → ℝ) : Prop :=
  ∀ᶠ N in atTop, ∃ hk : k ≤ combine N r, ∀ v : Word A N,
    (∫ z in {z | window (box N) z = v}, G z ∂p) =
      ∑ w, q.real {x | window (box (combine N r)) x = w} *
        (transition K w).mass v * f (extract hk w)

variable [IsProbabilityMeasure q]

theorem output_pair : Output K q ((pair K q).map Prod.snd) := by
  refine .of_forall fun N v => ?_
  rw [map_measureReal_apply measurable_snd
    (show MeasurableSet {z | window (box N) z = v} from
      measurable_window _ (measurableSet_singleton v)),
    split_event (word_measurable (combine N r) measurable_fst)]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact ((linked_pair K q) N w v).trans (congrArg (· * (transition K w).mass v)
    (first_mass K q w))

theorem pair_read (hf : Test f B) (hk : k ≤ combine N r) (v : Word A N) :
    (∫ e in {e | word N Prod.snd e = v}, f (word k Prod.fst e) ∂pair K q) =
      ∑ w, q.real {x | window (box (combine N r)) x = w} *
        (transition K w).mass v * f (extract hk w) := by
  let S (w : Word H (combine N r)) :=
    {e : (Site → H) × (Site → A) | word (combine N r) Prod.fst e = w ∧ word N Prod.snd e = v}
  have hS (w) : MeasurableSet (S w) :=
    (word_measurable _ measurable_fst (measurableSet_singleton w)).inter
      (word_measurable _ measurable_snd (measurableSet_singleton v))
  have hd : Pairwise (Disjoint on S) := by
    intro w u h
    exact Set.disjoint_left.mpr fun _ hw hu => h (hw.1.symm.trans hu.1)
  have he : {e : (Site → H) × (Site → A) | word N Prod.snd e = v} = ⋃ w, S w := by
    ext e
    exact ⟨fun h => Set.mem_iUnion.mpr ⟨_,rfl,h⟩,fun h => (Set.mem_iUnion.mp h).choose_spec.2⟩
  have hi : Integrable (fun e => f (word k Prod.fst e)) (pair K q) :=
    (hf.comp (word_measurable k measurable_fst)).integrable (pair K q)
  rw [he,integral_iUnion_fintype hS hd (fun _ => hi.integrableOn)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [setIntegral_congr_fun (f := fun e => f (word k Prod.fst e)) (g := fun _ => f (extract hk w)) (hS w)
    (fun _ hw => congrArg f (congrArg (extract hk) hw.1)),setIntegral_const,smul_eq_mul]
  exact congrArg (· * f (extract hk w)) (((linked_pair K q) N w v).trans
    (congrArg (· * (transition K w).mass v) (first_mass K q w)))

variable [IsProbabilityMeasure p] {K q p}

theorem Output.eq (h : Output K q p) : (pair K q).map Prod.snd = p := by
  have he := alignment (μ := pair K q) (ρ := p) measurable_snd measurable_id
    (integrable_const (1:ℝ)) (integrable_const (1:ℝ))
  have hw : ∀ᶠ N in atTop, ∀ v : Word A N,
      (∫ e in {e | word N Prod.snd e = v}, (1:ℝ) ∂pair K q) =
        ∫ d in {d | word N id d = v}, (1:ℝ) ∂p := by
    filter_upwards [h,output_pair K q] with N h₁ h₂ v
    have hh := (h₂ v).trans (h₁ v).symm
    rw [map_measureReal_apply measurable_snd
      (show MeasurableSet {z | window (box N) z = v} from
        measurable_window _ (measurableSet_singleton v))] at hh
    simp only [setIntegral_const,smul_eq_mul,mul_one]
    exact hh
  ext s hs
  rw [← ofReal_measureReal,← ofReal_measureReal (μ := p),map_measureReal_apply measurable_snd hs]
  exact congrArg ENNReal.ofReal (by
    simpa only [setIntegral_const,smul_eq_mul,mul_one,Set.preimage_id] using he hw s hs)

omit [IsProbabilityMeasure p] in
theorem Predicts.integral {G : (Site → A) → ℝ} (h : Predicts K q p f G)
    (hf : Test f B) (hg : Integrable G p) {s : Set (Site → A)} (hs : MeasurableSet s) :
    (∫ z in s, G z ∂p) = ∫ e in Prod.snd ⁻¹' s, f (word k Prod.fst e) ∂pair K q := by
  refine alignment measurable_id measurable_snd hg
    ((hf.comp (word_measurable k measurable_fst)).integrable (pair K q)) ?_ s hs
  filter_upwards [h] with N hN v
  obtain ⟨hk,he⟩ := hN
  exact (he v).trans (pair_read K q hf hk v).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
