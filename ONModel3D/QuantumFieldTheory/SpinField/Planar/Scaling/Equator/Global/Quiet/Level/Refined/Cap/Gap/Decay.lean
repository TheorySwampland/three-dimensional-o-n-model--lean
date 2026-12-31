module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Gap.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Support
import Mathlib.Tactic.Positivity

/-! A gain on the even part is enough for local preparations. The
commutation margin absorbs the fixed enlargement in the square test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap

open Set Metric Filter Real
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Refined.Decay
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {Ω : H} {T : Set ℂ} {A : VonNeumannAlgebra H}

def Gain (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (U : Motion H) (T : Set ℂ)
    (A : VonNeumannAlgebra H) : Prop :=
  ∀ Y ∈ A.commutant, ‖Y Ω‖ = 1 → ∃ B q : ℝ, 0 ≤ B ∧ 1 < q ∧ q ≤ 2 ∧
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ p ∈ closure T,
      Quarter.Even (M (ball p (100*s))) Ω (Y Ω) (U (Y Ω)) (B*s^q)

variable [TopologicalSpace.SeparableSpace H]

theorem prices (w : Seamless M) (d : Read.Dyadic.Detects M Ω)
    (hΩ : ‖Ω‖ = 1) (U : Motion H) (hv : U Ω = Ω) (hm : ∀ E, conjugate U (M E) = M E)
    (hT : T.Nonempty) (h : Window.Room M T A) (g : Gain M Ω U T A) :
    Window.Prices M Ω T A := by
  intro Y hY hx n R hR
  obtain ⟨B,q,hB,hq,hq',v⟩ := g Y hY hx
  obtain ⟨a,ha,hg⟩ := Piece.growth w d n hR
  refine ⟨1024*(B+1),(q-1)/2,by positivity,half_pos (sub_pos.mpr hq),?_⟩
  have ht : Tendsto (fun s : ℝ => B*s^q + 4*s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero,add_zero,Real.rpow_two] using
      ((power (zero_lt_one.trans hq)).const_mul B).add
        ((power (show (0:ℝ)<2 by norm_num)).const_mul 4)
  have hr : Tendsto (fun s : ℝ => 100*s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
        (s := Ioi 0))).const_mul (100:ℝ)
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_pos (by norm_num) hs
  filter_upwards [self_mem_nhdsWithin,v,hg,tends.eventually (eventually_ge_atTop 62),
    tends.eventually (eventually_ge_atTop (2*‖Y‖)),ht.eventually_le_const zero_lt_one,
    hr.eventually h.balls,price ha hB hq hq'] with s hs hp h₁ hk hc he hr' hd N S V u hu
  change 0 < s at hs
  rw [← Refined.Decay.small hs] at he
  have hl : ∃ p ∈ closure T, ∀ z ∈ N ∪ S ∪ V, dist z p ≤ 40*s := by
    rcases (N ∪ S ∪ V).eq_empty_or_nonempty with hz | ⟨p,hm⟩
    · exact ⟨_,subset_closure hT.choose_spec,by simp [hz]⟩
    exact ⟨p,hu hm,fun z hz => u.size z hz p hm⟩
  obtain ⟨p,hm',hu'⟩ := hl
  have hy : Y ∈ (M (ball p (100*s))).commutant :=
    VonNeumannAlgebra.mem_commutant_iff.mpr fun _ hA =>
      VonNeumannAlgebra.mem_commutant_iff.mp hY _ (hr' p hm' hA)
  obtain ⟨e,f⟩ := pair U hv (hm _) hy hx
  have hf : Flip M Ω (Y Ω) (U (Y Ω)) := ⟨U,hv,rfl,hm⟩
  exact (bound w hΩ hx ((U.norm_map _).trans hx) hf ⟨e,f,hp p hm'⟩ ha hB
    (by positivity) hs hk hc he hu' (h₁ _ _ _ u p hu') u).trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Gap
