module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Shift

/-! A translated correction contributes zero to the letter test after
the original field part has been subtracted. Add two complete reports
by integrating their scores against the same observed word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open Finset
open scoped Classical RealInnerProductSpace

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Critical Stress Recovery.Smooth.Exterior

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {μ : FieldLaw 2} {Δ : ℝ}
    {X Y : Field 2 → ℝ} {r R : Spacing} {W : Reader A} {a u : ℝ}

variable {q : Letters A} {F F' : Hilbert q} {H H' : Field 2 → ℝ}
    {V V' : Field 2 → A → ℝ}

theorem Report.add (hr : Report μ W F H V) (hs : Report μ W F' H' V')
    (hH : Measurable H) (hH' : Measurable H')
    (hV : ∀ b, Measurable fun ω => V ω b) (hV' : ∀ b, Measurable fun ω => V' ω b)
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B)
    (hb' : ∃ B, ∀ ω, |H' ω| ≤ B ∧ Variation V' ω ≤ B) :
    Report μ W (F+F') (H+H') (V+V') := by
  intro S h w
  have hi : Integrable (fun ω => H ω * probability W S w ω + inserted W V S h w ω)
      μ.toMeasure :=
    (Push.score_integrable μ W hH hV hb S w).congr (.of_forall (Push.score_origin W H V S h w))
  have hi' : Integrable (fun ω => H' ω * probability W S w ω + inserted W V' S h w ω)
      μ.toMeasure :=
    (Push.score_integrable μ W hH' hV' hb' S w).congr (.of_forall (Push.score_origin W H' V' S h w))
  rw [inner_add_right,hr S h w,hs S h w,← integral_add hi hi']
  apply integral_congr_ae
  exact .of_forall fun ω => by simp only [Pi.add_apply, inserted,add_mul,add_add_add_comm]

namespace Annulus

theorem replace (q : Letters A) (hμ : ConformalLaw μ Δ) (hw : Inside W a) (ha : 0 < a)
    (hu : a + 2*R.val < u) (hub : u < 1/2)
    (hs : Recovery.Separation.Conditional μ (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (hX : Local r X) (hy : Prediction μ R X Y) (n : ℕ) :
    ∃ V : Field 2 → A → ℝ,
      (∀ b, Measurable[information (core u)] fun ω => V ω b) ∧
      (∀ ω, ∑ b, V ω b = 0) ∧
      (∃ B, ∀ ω, Variation V ω ≤ B) ∧
      (∀ p : ℕ, 0 < p → lpNorm (Variation V) p μ.toMeasure ≤
        4*(width n:ℝ)^3 * lpNorm X p μ.toMeasure) ∧
      Report μ W (0 : Hilbert q) (tiled n Y - tiled n X) V := by
  obtain ⟨V,hV,hz,⟨B,hB⟩,hm,he⟩ := shift hμ hw ha hu hub hs hX hy n
  refine ⟨V,hV,hz,⟨B,hB⟩,hm,?_⟩
  intro S hs' w
  have hi (H : Field 2 → ℝ) (h : Local r H ∨ Local R H) :
      Integrable (fun ω => tiled n H ω * probability W S w ω) μ.toMeasure := by
    have hh : MemLp H 2 μ.toMeasure := h.elim (fun hx => hx.mem _ _) (fun hy => hy.mem _ _)
    exact ((tiled_mem (p := 2) hμ n hh).integrable one_le_two).mul_bdd
      (Push.measurable_probability W S w).aestronglyMeasurable
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (Push.probability_abs ..))
  have hiV : Integrable (inserted W V S hs' w) μ.toMeasure :=
    Integrable.of_bound (Push.measurable_inserted W V (fun b => (hV b).mono
      (information_le _) le_rfl) S hs' w).aestronglyMeasurable B
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le ((Push.inserted_abs ..).trans (hB ω)))
  rw [inner_zero_right]
  have ht := he S hs' w
  have hR : Integrable (fun ω => tiled n Y ω * probability W S w ω + inserted W V S hs' w ω)
      μ.toMeasure := (hi Y (.inr hy.local)).add hiV
  have hL := hi X (.inl hX)
  have ht' := sub_eq_zero.mpr ht.symm
  rw [← integral_sub hR hL] at ht'
  refine Eq.trans ht'.symm (integral_congr_ae (.of_forall fun ω => ?_))
  simp only [Pi.sub_apply,sub_mul]
  exact sub_add_eq_add_sub _ _ _ |>.symm

end Annulus

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
