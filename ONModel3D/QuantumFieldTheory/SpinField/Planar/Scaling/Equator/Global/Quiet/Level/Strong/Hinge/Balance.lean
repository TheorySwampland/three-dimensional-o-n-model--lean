module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Average
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Integrated price for a circular edge. Its angular parameter
changes sign at each of the two smaller displays. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Real Set MeasureTheory Filter

variable {P : ℝ → ℝ → ℝ → ℝ → Prop} {l₀ ρ δ L D l w : ℝ}

structure Sweep (P : ℝ → ℝ → ℝ → ℝ → Prop) (ρ δ l₀ L : ℝ) : Prop where
  scale : Scale ρ δ l₀
  pos : 0 < L
  step : ∀ {l s : ℝ}, Size δ l₀ l s →
    ∃ (J : ℝ → ℝ) (B σ : ℝ),
      Monotone J ∧ (∀ u, 0 ≤ J u) ∧ (∀ u, J u ≤ B) ∧ 0 ≤ σ ∧ σ*B ≤ L*cost l s ∧
      ∀ᵐ u : ℝ, u ∈ zone → ∀ d, P (ρ*l) (width (ρ*l) (4*s)) (-u) d →
        P l (width l s) u (J (u+σ)-J u + 2*d)

def Reserve (P : ℝ → ℝ → ℝ → ℝ → Prop) (δ l₀ : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ {l s}, Size δ l₀ l s → ∀ u ∈ zone, P l (width l s) u (D/s)

theorem Sweep.iteration (g : Sweep P ρ δ l₀ L) (h : Reserve P δ l₀) :
    ∃ D, Iteration (fun l w => Average (P l w)) ρ δ l₀ L D := by
  obtain ⟨D,hD,h⟩ := h
  refine ⟨22*D,g.scale,g.pos,fun {_ _ _ _} hp he => hp.mono he,?_,?_⟩
  · intro l s hs
    rw [mul_div_assoc]
    exact Average.constant (div_nonneg hD (zero_le_one.trans hs.one)) (h hs)
  intro l s c hs hc
  obtain ⟨J,B,σ,hm,hn,hb,hσ,ht,hp⟩ := g.step hs
  exact (Average.step hm hn hb hσ hc hp).mono (add_le_add ht le_rfl)

theorem Sweep.price (g : Sweep P ρ δ l₀ L) (h : Reserve P δ l₀)
    (hl : l ∈ Ioc 0 l₀) (hw : 0 < w) (hu : w ≤ δ*l^2) :
    Average (P l w) (3*L*(w/l^2 * log (l/w))) := by
  obtain ⟨D,hD⟩ := g.iteration h
  exact hD.limit hl hw hu

theorem Reserve.of_eventual {M : ℝ} (hm : 0 ≤ M)
    (hmono : ∀ {l w u C D}, P l w u C → C ≤ D → P l w u D)
    (hi : ∀ {l s}, Size δ l₀ l s → ∀ u ∈ zone, P l (width l s) u M)
    (hr : ∀ᶠ s in Filter.atTop, ∀ l, Size δ l₀ l s → ∀ u ∈ zone, P l (width l s) u (D/s))
    (hd : 0 ≤ D) : Reserve P δ l₀ := by
  obtain ⟨N,hs⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and hr)
  have hp := zero_lt_one.trans_le (hs N le_rfl).1
  refine ⟨N*M+D,by positivity,fun {l s} hl u hu => ?_⟩
  have ht := zero_lt_one.trans_le hl.one
  rcases le_total N s with h|h
  · exact hmono ((hs s h).2 l hl u hu)
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (mul_nonneg hp.le hm)) ht.le)
  exact hmono (hi hl u hu) ((le_div_iff₀ ht).mpr (by
    linarith only [mul_le_mul_of_nonneg_left h hm,hd]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
