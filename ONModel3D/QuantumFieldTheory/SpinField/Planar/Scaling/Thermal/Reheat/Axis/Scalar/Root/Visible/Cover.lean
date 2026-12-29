module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible.Integral
import Mathlib.Tactic.Linarith

/-! On a measurable piece of one probe neighborhood the error
is bounded by its volume times the local uniform error. Summing
over disjoint pieces preserves this bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics PhaseDiagram
open Critical.Rotation (chart_injective mirrorPair)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror)
open Plate.Lattice (negative square polynomial)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
local notation "θ" => axisReflection 0 0

variable {S : LatticeFamily} {Q : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Length.Band}

open Stress.Multiple.Expansion.Window (Block)

variable {A : Block} {u : Spacing} {ε : ℝ}

open Plate.Lattice (continuous_polynomial polynomial_negative)
open scoped ENNReal

def Fits (b : ℕ → Length.Band) (a z : ℕ → Spacing) (u : Spacing)
    (A : Block) (ε : ℝ) (D : Set (Config 2 A.n)) : Prop :=
  ∃ p : Probe →₀ ℝ, ∀ᶠ k in atTop, ∀ Z : Ω → ℝ, negative Z →
    |(∫ x in D, cross (b k) (integrand u (a k) (z k) A x) Z) -
      cross (b k) (polynomial (a k) (z k) p) Z| ≤
        ε * Real.sqrt (square (b k) Z) * volume.real D

def Covers (b : ℕ → Length.Band) (a z : ℕ → Spacing) (u : Spacing)
    (A : Block) (ε : ℝ) (K : Set (Config 2 A.n)) : Prop :=
  ∃ U, K ⊆ U ∧ MeasurableSet U ∧ ∀ D ⊆ U, MeasurableSet D → volume D < ∞ →
    Fits b a z u A ε D

theorem piece (ha : Vanishing a) (hε : 0 < ε) {D : Set (Config 2 A.n)}
    (hD : volume D < ∞) (p : Probe →₀ ℝ)
    (h : ∀ᶠ k in atTop, ∀ x ∈ D, negative (integrand u (a k) (z k) A x) ∧
      square (b k) (integrand u (a k) (z k) A x - polynomial (a k) (z k) p) ≤ ε^2) :
    Fits b a z u A ε D := by
  refine ⟨volume.real D • p,?_⟩
  have hn : ∀ᶠ k in atTop, negative (polynomial (a k) (z k) p) :=
    polynomial_negative z p ha
  filter_upwards [h,hn,Tendsto.eventually_le_const zero_lt_one (lens_vanishing ha)]
    with k hk hk' hl Z hz
  let V := polynomial (a k) (z k) p
  have he : polynomial (a k) (z k) (volume.real D • p) = volume.real D • V := by
    dsimp only [V]
    rw [poly,map_smul,poly]
  have hf := (cross_integrable (b k) (z k) u A hl hz.1).integrableOn (s := D)
  have hg : IntegrableOn (fun _ : Config 2 A.n => cross (b k) V Z) D volume :=
    integrableOn_const hD.ne
  have hh : cross (b k) (volume.real D • V) Z =
      ∫ _x in D, cross (b k) V Z := by
    rw [cross_left,setIntegral_const,smul_eq_mul]
  rw [he,hh,← integral_sub hf hg,← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hD
  intro x hx
  obtain ⟨hx',hs⟩ := hk x hx
  rw [Real.norm_eq_abs,← cross_sub (b k) hx'.1 hk'.1 hz.1]
  exact cross_error (b k) hε.le (hx'.sub hk') hz hs

theorem union (ha : Vanishing a) {K L : Set (Config 2 A.n)}
    (hK : Covers b a z u A ε K) (hL : Covers b a z u A ε L) :
    Covers b a z u A ε (K ∪ L) := by
  obtain ⟨U,hu,hm,hf⟩ := hK
  obtain ⟨V,hv,hm',hg⟩ := hL
  refine ⟨U ∪ V,Set.union_subset_union hu hv,hm.union hm',?_⟩
  intro D hd hd' hD
  have hs : D \ U ⊆ V := fun _ hx => (hd hx.1).resolve_left hx.2
  obtain ⟨p,hp⟩ := hf (D ∩ U) Set.inter_subset_right (hd'.inter hm)
    ((measure_mono Set.inter_subset_left).trans_lt hD)
  obtain ⟨q,hq⟩ := hg _ hs (hd'.diff hm) ((measure_mono Set.sdiff_subset).trans_lt hD)
  refine ⟨p+q,?_⟩
  filter_upwards [hp,hq,Tendsto.eventually_le_const zero_lt_one (lens_vanishing ha)]
    with k hk hk' hl Z hz
  have he : polynomial (a k) (z k) (p+q) =
      polynomial (a k) (z k) p + polynomial (a k) (z k) q := by
    simp only [poly,map_add]
  have hx : (D ∩ U) ∪ (D \ U) = D := by
    ext x
    simp only [Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff]
    tauto
  have hdj : Disjoint (D ∩ U) (D \ U) := Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 h₁.2
  have hi := cross_integrable (b k) (z k) u A hl hz.1
  have hr := setIntegral_union hdj (hd'.diff hm) hi.integrableOn hi.integrableOn
  rw [hx] at hr
  rw [he,cross_add (b k) (continuous_polynomial _ _ _) (continuous_polynomial _ _ _) hz.1,
    hr,add_sub_add_comm,← measureReal_inter_add_sdiff hm hD.ne,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (hk Z hz) (hk' Z hz))

theorem compact (h : Realization S b a z Q) (hS : IsRawField S) (u : Spacing)
    (A : Block) {K : Set (Config 2 A.n)} (hK : IsCompact K)
    (hp : ∀ x ∈ K, Rotation.Positive 0 (image x)) (hε : 0 < ε) :
    Fits b a z u A ε K := by
  have hc : Covers b a z u A ε K := by
    refine hK.induction_on ?_ ?_ (fun _ _ => union h.fine) ?_
    · refine ⟨∅,Set.Subset.rfl,MeasurableSet.empty,fun D hd _ hD =>
        piece h.fine hε hD 0 ?_⟩
      exact Eventually.of_forall fun _ x hx => (hd hx).elim
    · rintro _ _ hs ⟨U,hu,hm,hf⟩
      exact ⟨U,hs.trans hu,hm,hf⟩
    · intro x hx
      obtain ⟨p,U,ho,hu,he⟩ := near h hS u A (hp x hx) hε
      refine ⟨U,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu),U,Set.Subset.rfl,
        ho.measurableSet,fun D hd _ hD => piece h.fine hε hD p ?_⟩
      exact he.mono fun _ ht x hx => ht x (hd hx)
  obtain ⟨U,hu,_,hf⟩ := hc
  exact hf _ hu hK.measurableSet hK.measure_lt_top

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Visible
end
