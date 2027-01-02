module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Cut
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Telescope the centered input on the final report itself. No exterior reading is chosen before taking the free first moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace

open Finset PowerSeries WordJet TreeJet
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ] {V : Finset Site}
    {Q : Model (↥V → A)} {P : Panel (↥V → A)}
    {S : System (↥V → A) κ} {d : Fee κ} {i j m n k : ℕ}
    {r w c e z c' e' z' B R M : ℝ}
    {X Y : (↥V → A) → Direction}

attribute [local instance] Panel.finite

def count (κ : Type) [Fintype κ] (n : ℕ) (M : ℝ) :=
  1+n*(Fintype.card κ*(Fintype.card κ*(5*M)))

def cost (d : Fee κ) (R z e : ℝ) (n : ℕ) (M : ℝ) :=
  R^3*d.top 1 z e + n*(Fintype.card κ*(d.cut 1 e*M))

theorem expansion (h : Route S d n) (hp : d.Paid 1 0 e) (hn : m+n ≤ d.m)
    (hb : 1 ≤ B) (hr : 1 ≤ R) (hu : d.rate B ≤ 1) (hM : 0 ≤ M)
    {f : (h.panel 0).I → Direction}
    (hf : (h.panel 0).Tracked S d m X f) (hz : (h.panel 0).charge.mass d.k d.r f ≤ z)
    (hX : ∀ i < n, ∀ b, testNorm d.k d.r (S.column B R X i b) ≤ M) :
    Output S.law (h.panel n) d.k d.r (volume B R n) X
      (count κ n M*d.B^(m+n)) (count κ n M*d.ξ) (cost d R z e n M) := by
  obtain ⟨g,hg,hg'⟩ := h.run hf hz (Nat.zero_le n) (by simpa only [Nat.sub_zero] using hn)
  rw [Nat.sub_zero] at hg hg'
  have hc : Output S.law (h.panel n) d.k d.r (volume B R n)
      (S.transfer 0 n X) (d.B^(m+n)) d.ξ (R^3*d.top 1 z e) := by
    refine ⟨g,hg.mono (Set.Subset.refl _) le_rfl (d.prediction hn),?_⟩
    have ht := first hp (show n ≤ d.m by omega) (((h.panel 0).charge.mass_pos ..).trans hz)
      (zero_le_one.trans hb) (zero_le_one.trans hr) hu
    exact (mul_le_mul_of_nonneg_left hg' (by unfold volume; positivity)).trans ht
  have ho := cut h hp (by omega) hb hr hu hM hX
  have he := hc.add ho (by unfold volume; positivity)
  rw [← S.telescope] at he
  refine he.mono ?_ ?_ le_rfl
  · have hs := pow_le_pow_right₀ d.scale (Nat.le_add_left n m)
    unfold count
    rw [add_mul,one_mul]
    apply add_le_add le_rfl
    simp only [mul_assoc]
    gcongr
  unfold count
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace
end
