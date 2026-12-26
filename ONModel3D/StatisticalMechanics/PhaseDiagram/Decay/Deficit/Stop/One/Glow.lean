module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Coefficient

/-! The centered report coefficient for any bounded scalar reading. The derivative term is
the next column, with three insertions on the same side and one extra-signal covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder

open MeasureTheory Finset Table.Partition Table.Partition.Series
open Report (Record)
open Pair (Natural Form value)
open Walk (Entry blank)

namespace Pair

variable {U : Type}

theorem no_right (M : Series (U ⊕ Fin 0) ℝ) : low false M = 0 := by
  ext B
  rw [low_apply,Series.zero_apply]
  refine ite_eq_right fun ⟨ho,hb,_⟩ => ?_
  obtain ⟨i,hi⟩ := card_pos.mp hb
  rcases i with i | i
  · exact Bool.false_ne_true (ho _ hi).symm
  · exact i.elim0

theorem no_grade {r : ℕ} (hr : 0 < r) (M : Series (U ⊕ Fin 0) ℝ) : grade false r M = 0 := by
  ext B
  rw [grade,cut,Series.zero_apply]
  refine ite_eq_right fun ⟨ho,hb⟩ => ?_
  obtain ⟨i,hi⟩ := card_pos.mp (hr.trans_eq hb.symm)
  rcases i with i | i
  · exact Bool.false_ne_true (ho _ hi).symm
  · exact i.elim0

theorem single_flux [DecidableEq U] {B : Series (U ⊕ Fin 0) ℝ} (hb : B ∅ = 0) (M H : Series (U ⊕ Fin 0) ℝ) :
    flux Table.Partition.Pure B M H = sideFlux true B M H := by
  simp only [flux_eq hb,no_right,sideFlux,no_grade (by decide : 0 < 2),
    no_grade (by decide : 0 < 3)]
  ring

theorem extra_noise {J : Type} [DecidableEq J] (p : Finset J → Prop) [DecidablePred p]
    (ρ : ℝ) (M Mr N A B : Series J ℝ) :
    noiseTerm p ρ M Mr N (A+B) = noiseTerm p ρ M Mr N A + corrected p M B := by
  simp only [noiseTerm,corrected]
  ring

end Pair

namespace Walk

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K : ℕ} (T : Walk μ K)
  {Q : V → Ω → ℝ} {F : Ω → ℝ} {k : Fin K} {ξ : Record K} {v : Ω → ℝ} {γ : ℝ} {z : V}

theorem rise_single (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F) (l : ℕ)
    (ξ : Record K) (z : V) (a : Entry V) :
    lift (T.column Pair.Front F (frontSlots Q z a (blank V)) l ξ) univ =
      T.single Q F l ξ (prepend z a) := by
  let e := Pair.frontEquiv a.1 0
  let f : Fin (a.1+1) ⊕ Fin 0 → Ω → ℝ := slots Q (prepend z a) (blank V)
  have hf : f ∘ e.toEmbedding = frontSlots Q z a (blank V) := slots_prepend Q z a _
  have h₁ : pull e.toEmbedding (T.column Table.Partition.Pure F f l ξ) =
      T.column Pair.Front F (frontSlots Q z a (blank V)) l ξ := by
    unfold column
    rw [pull_corrected e.toEmbedding Table.Partition.Pure Pair.Front Pair.front_pure,
      Low.moments_pull,Low.moments_pull,hf]
  have h₂ : insert none ((univ : Finset (Joint a (blank V))).map Function.Embedding.some) = univ := by
    ext i
    cases i <;> simp
  rw [← h₁,lift_apply,h₂,pull,map_univ_equiv]
  exact T.read_blank hQ hF l ξ (prepend z a)

/-- The substitution of the observed site at the first slot. -/
theorem glow_front (hQ : ∀ x, Tame μ (Q x)) (hF : Tame μ F) (hv : Tame μ v)
    (hm : T.mass k.val ξ ≠ 0) (hs : ∀ ω, T.signal k ξ ω = γ * Q z ω + v ω)
    (a b : Entry V) :
    T.glowForm Q F k ξ a b =
      const γ * lift (T.column Pair.Front F (frontSlots Q z a b) k.val ξ) -
      Pair.adjustment (T.mean k.val ξ v) (T.reports Q k ξ a b) (T.responses Q k ξ v a b) *
        T.readForm Q F k.val ξ a b +
      T.readForm Q (fun ω => v ω * F ω) k.val ξ a b := by
  let f := frontSlots Q z a b
  let E := T.mean k.val ξ
  let M := moments E (fun _ => 1) f
  let N := moments E F f
  let Mv := moments E v (slots Q a b)
  have hf (i : Option (Joint a b)) : Tame μ (f i) := by
    cases i with
    | none => exact hQ z
    | some i => exact tame_slots a b hQ i
  have hm1 : M ∅ = 1 := (moments_empty _ _ _).trans (mean_one hm)
  have h₁ : moments E (T.signal k ξ) (slots Q a b) = const γ * lift M + Mv := by
    have h := moments_linear (T.density_integrable k.val ξ) (T.mass k.val ξ) hf (Tame.const 1)
      hv γ (r := T.signal k ξ) hs
    simp only [mul_one] at h
    exact h
  have h₂ : moments E (fun ω => T.signal k ξ ω * F ω) (slots Q a b) = const γ * lift N +
      moments E (fun ω => v ω * F ω) (slots Q a b) :=
    moments_linear (T.density_integrable k.val ξ) (T.mass k.val ξ) hf hF hv γ (r := T.signal k ξ) hs
  have h₃ : T.drift k ξ = γ * lift M ∅ + E v := by
    rw [drift,show T.signal k ξ = _ from funext hs]
    rw [show M = _ from rfl,moments_lift,moments_empty]
    simp only [one_mul]
    exact ratio_linear (T.density_integrable k.val ξ) (hQ z) hv γ (T.mass k.val ξ)
  have h₄ := Pair.noise_front M N Mv γ (E v) hm1 (moments_empty _ _ _)
  dsimp only at h₄
  rw [← h₃,← h₁] at h₄
  have h₅ : base M = moments E (fun _ => 1) (slots Q a b) := moments_base _ _ _
  have h₆ : base N = moments E F (slots Q a b) := moments_base _ _ _
  rw [h₅,h₆] at h₄
  rw [glowForm,h₂,Pair.extra_noise,h₄]
  rfl

end Walk

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder
end
