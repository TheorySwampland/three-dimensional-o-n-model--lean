module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Rise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Opening.Inward
import Mathlib.Topology.Bases
import Mathlib.Tactic.Linarith

/-! For any signed transverse coordinate almost every width has no
isolated lower contour. At almost every inward displacement one may
therefore choose a width with the three simultaneous dualities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening

open Set
open Refined.Cell (Seam)
open UniqueCFT.Entropy.Sweep (PlanarLocal)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K b w h ε : ℝ} {D T A B : Set ℂ} {d φ : ℂ → ℝ}
    {M : Set ℂ → VonNeumannAlgebra H} {x : H}

open TopologicalSpace Filter MeasureTheory
open Loop.Time

def regular (f : ℂ → ℝ) (w : ℝ) : Prop :=
  ∀ z, f z ≤ w → z ∈ closure {u | f u < w}

theorem countable_singular (f : ℂ → ℝ) : {w | ¬ regular f w}.Countable := by
  refine ((countable_countableBasis ℂ).image (fun U => sInf (f '' U))).mono ?_
  intro w hw
  change ¬ ∀ z, f z ≤ w → z ∈ closure {u | f u < w} at hw
  push Not at hw
  obtain ⟨z,hz,hu⟩ := hw
  obtain ⟨U,hU,hz',hi⟩ := (isBasis_countableBasis ℂ).exists_subset_of_mem_open
    (show z ∈ (closure {u | f u < w})ᶜ from hu) isClosed_closure.isOpen_compl
  have hl (y) (hy : y ∈ U) : w ≤ f y :=
    le_of_not_gt fun h => hi hy (subset_closure h)
  refine ⟨U,hU,IsLeast.csInf_eq ?_⟩
  exact ⟨⟨z,hz',hz.antisymm (hl z hz')⟩,by rintro _ ⟨y,hy,rfl⟩; exact hl y hy⟩

variable [SeparableSpace H] {τ : ℕ → ℝ} {V : Filter Light.Index}
    {a c : ℝ} {U R S : ℝ → ℝ → Set ℂ} {f : ℂ → ℝ}

local notation "𝓜" => planeNet G.net

theorem chosen (q : Lower.Source G τ V) (f : ℂ → ℝ) (hac : a < c)
    (hu : Nested (Ioo (-b) 0) (-c) (-a) (fun r t => U (-r) (-t)))
    (hr : Nested (Ioo 0 b) a c R)
    (hs : Nested (Ioo 0 b) (-c) (-a) (fun r t => S r (-t))) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ s ∈ Ioo 0 b, s ∉ E → ∃ w ∈ Ioo a c,
      regular f w ∧ DualAt 𝓜 (U s w) ∧ DualAt 𝓜 (R s w) ∧ DualAt 𝓜 (S s w) := by
  refine ⟨_,(((hu.exception q).image Neg.neg).union (hr.exception q)).union (hs.exception q),
    fun s hs' hn => ?_⟩
  have h₁ : {w ∈ Ioo a c | ¬ DualAt 𝓜 (U s w)}.Countable := by
    apply reversed_width
    by_contra h
    have hm : -s ∈ Ioo (-b) 0 := ⟨neg_lt_neg hs'.2,neg_lt_zero.mpr hs'.1⟩
    exact hn (.inl (.inl ⟨-s,⟨hm,by simpa only [neg_neg] using h⟩,neg_neg s⟩))
  have h₂ : {w ∈ Ioo a c | ¬ DualAt 𝓜 (R s w)}.Countable :=
    by_contra fun h => hn (.inl (.inr ⟨hs',h⟩))
  have h₃ : {w ∈ Ioo a c | ¬ DualAt 𝓜 (S s w)}.Countable :=
    reversed_width (E := S s) (by_contra fun h => hn (.inr ⟨hs',h⟩))
  have he := (((h₁.union h₂).union h₃).union (countable_singular f))
  by_contra h
  have hz : (Ioo a c).Countable := by
    refine he.mono fun w hw => ?_
    by_cases hu : regular f w
    · by_cases ht : DualAt 𝓜 (U s w)
      · by_cases hv : DualAt 𝓜 (R s w)
        · exact .inl (.inr ⟨hw,fun hp => h ⟨w,hw,hu,ht,hv,hp⟩⟩)
        exact .inl (.inl (.inr ⟨hw,hv⟩))
      exact .inl (.inl (.inl ⟨hw,ht⟩))
    exact .inr hu
  have he' := hz.measure_zero volume
  rw [Real.volume_Ioo] at he'
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hac)).ne' he'

omit [SeparableSpace H] in
theorem exterior_mono {A B : Set ℂ} (h : A ⊆ B) :
    exterior B ⊆ exterior A :=
  compl_subset_compl.mpr (closure_mono h)

omit [SeparableSpace H] in
theorem exterior_inside {A B : Set ℂ} (ho : IsOpen A) (h : closure B ⊆ A) :
    closure (exterior A) ⊆ exterior B := by
  have hi : closure (exterior A) ⊆ Aᶜ :=
    closure_minimal (compl_subset_compl.mpr subset_closure) ho.isClosed_compl
  exact hi.trans (compl_subset_compl.mpr h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Opening
end
