module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Series.Orders
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the depth exponent from the terminal estimate.
The common register and all other estimates are independent of
the depth subsequently selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series

open Set Real
open Terminal (EndListed LinkListed Links Leaves)

def Chosen (t : ℝ × ℝ → ℝ) :=
  Clock t ∧ (∀ n e j, LinkListed t (step n e) j) ∧
    ∀ n e k i, EndListed t (step n e) k i

theorem chosen : Requires Chosen := by
  refine clock.and (Requires.and ?_ ?_)
  · exact Requires.all fun n => Requires.all fun e =>
      Requires.all (Terminal.requires_link (step n e))
  exact Requires.all fun n => Requires.all fun e => Requires.all fun k =>
    Requires.all (Terminal.requires_end (step n e) k)

variable {F : Readout} {t : ℝ × ℝ → ℝ} {f : ℝ → ℝ}

theorem schedule (ht : Chosen t) (hc : Congruence.Law F t)
    (hl : Congruence.Leg F t) (hf : Centered F t f) (ha : Links F t) (hb : Leaves F t)
    (he : Rate F) : Fan.Schedule F f := by
  obtain ⟨E,hE,b,hb',r,hr,he'⟩ := hb
  obtain ⟨B,hB,hbB⟩ := choose_depth hb'
  obtain ⟨U,hU,u,hu,s,hs,h₁⟩ := extract he B
  obtain ⟨V,hV,v,hv,y,hy,h₂⟩ := ha
  let D := U+V+2*π*E
  let σ := min 1 (min u v)
  have hD : 0 < D := by unfold D; positivity
  have hσ : 0 < σ := lt_min one_pos (lt_min hu hv)
  obtain ⟨hσ₁,hσ'⟩ := le_min_iff.mp (le_refl σ : σ ≤ min 1 (min u v))
  obtain ⟨hσ₂,hσ₃⟩ := le_min_iff.mp hσ'
  refine ⟨B,hB,constant D σ,constant_pos hD hσ,σ,hσ,
    min (1/1000) (min s (min y r)),lt_min (by norm_num) (lt_min hs (lt_min hy hr)),?_⟩
  intro n i e k
  dsimp only
  intro h hk
  obtain ⟨h₀,h₃⟩ := le_min_iff.mp h.2
  obtain ⟨h₄,h₅⟩ := le_min_iff.mp h₃
  obtain ⟨h₆,h₇⟩ := le_min_iff.mp h₅
  have hh : step n e ∈ Ioc (0:ℝ) 1 := ⟨h.1,by linarith only [h₀]⟩
  have hk' := first_depth hh hk.2
  have hpow : 2*π/(2:ℝ)^k ≤ step n e ^ 4 :=
    hk.2.trans (pow_le_pow_of_le_one hh.1.le hh.2 hB.le)
  have be (j : ℕ) (_hj : j < k) : Bounds (cost D (step n e) σ j) (link F (step n e) j) :=
    (h₂ _ ⟨h.1,h₆⟩ j (ht.2.1 n e j)).1.weaken
      (lift hh hV (show V ≤ D by unfold D; linarith only [hU,mul_pos (mul_pos two_pos pi_pos) hE]) hσ₃ j)
  have hg := (h₁ n e k ⟨h.1,h₄⟩ hk' hk.1).inflate hh hU
    (show U ≤ D by unfold D; linarith only [hV,mul_pos (mul_pos two_pos pi_pos) hE]) hσ₂
  have hm := hg.bill hD hh.1 hσ
    (fun j _ => he' _ ⟨h.1,h₇⟩ k hpow j (ht.2.2 n e k j)) be
  have he'' : 2*π*E ≤ D := by unfold D; linarith only [hU,hV]
  exact (ht.1 n i e k ⟨h.1,h₀⟩ hk' F f hc hl hf _ _ _ _ _ hm).weaken
    (price_le hD hh.1 hσ (last_cost hh hb' hbB hσ₁ hE he'' hk.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow.Series
end
