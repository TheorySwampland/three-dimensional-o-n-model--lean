module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Zero.Part
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Axial

/-! Two bounds on the same signed dyadic part. The fourth norm retains a
thin-slab gain and the square norm retains the full gain of the marked slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero

open MeasureTheory Ladder
open Cumulant.Count (lowPart low_part partSize norm_interpolate interpolate_le)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r k : ℕ} {ρ C s w : ℝ}

/-- Exponent after retaining one hundredth of a power of the thickness and
interpolating to the fourth Schatten norm. -/
def decay (ρ : ℝ) (r : ℕ) : ℝ := (ρ - 3/2) * r + 1/100 + 3/4

structure Estimate (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ)
    (ρ C : ℝ) : Prop where
  radius : 1 ≤ R
  rate : ρ ≤ 1.0001
  constant : 1 ≤ C
  square : ∀ {s w : ℝ} {r k : ℕ}, 2 ≤ r → r ≤ 3 → k ≤ Nat.log 2 R →
    ∀ {W : Type} [Fintype W] [DecidableEq W] {a : Fin r} {g : W → {l // l ≠ a} → SiteIn s w R},
      Function.Injective g → ∀ (b : Fin r) (I : Joint.Mark R) (P : SiteIn s w R → W → Prop),
      (∀ x y, P x y → Lift.test (I.label s w) (Cumulant.Count.glue a x (g y) b)) →
      Schatten.norm 2 (Ladder.Low.keep P (part i j ν R a g k)) ≤
        C * I.size^(1/2:ℝ) * ((2:ℝ)^k)^power ρ r
  positive : ∀ {w : ℝ}, 1/R ≤ w → ∀ {r k : ℕ}, 2 ≤ r → r ≤ 3 → k ≤ Nat.log 2 R → ∀ a : Fin r,
    Schatten.norm 4 (lowPart i j ν R w a a 0 1 k) ≤ C * w^(1/100:ℝ) * ((2:ℝ)^k)^decay ρ r

theorem estimate (h : Setting β ν i j) (hρ₀ : 0 ≤ ρ) (hρ : ρ ≤ 1.0001) (C₀ : ℝ) :
    ∃ C ≥ (1:ℝ), ∀ R : ℕ, 1 ≤ R → IsRecord (double i j ν) ρ C₀ R → Estimate i j ν R ρ C := by
  obtain ⟨A,hA,hbox⟩ := box h hρ₀ hρ C₀
  obtain ⟨D,hD,hd⟩ := low_part h hρ₀ hρ C₀
  let C := max (2*A) (324*D)
  have hC : 1 ≤ C := le_trans (by linarith : 1 ≤ 2*A) (le_max_left _ _)
  refine ⟨C,hC,fun R hR hrec => ⟨hR,hρ,hC,?_,?_⟩⟩
  · intro s w r k h₂ h₃ hk W _ _ a g hg b I P hp
    have hi := I.size_pos
    refine ((hbox R hR hrec).part_two (Current.signed h.state).1 (by linarith)
      hR h₂ h₃ hk hg b I P hp).trans ?_
    have ha : 2*A ≤ C := le_max_left _ _
    gcongr
  · intro w hw r k h₂ h₃ hk a
    have hR₀ : (0:ℝ) < R := by exact_mod_cast hR
    have hR₁ : 1/(R:ℝ) ≤ 1 := (div_le_one hR₀).mpr (by exact_mod_cast hR)
    have hw₀ : 0 < w := lt_of_lt_of_le (by positivity) hw
    have hq : (1:ℝ) ≤ 2^k := one_le_pow₀ one_le_two
    have hr : (2:ℝ) ≤ r := by exact_mod_cast h₂
    have hpart := hd R hR hrec w 1 hw hR₁ 0 r h₂ h₃ a a (1/100) 0 (by norm_num)
      (by linarith) le_rfl (by norm_num) k hk
    refine ((norm_interpolate (by norm_num : (2:ℝ) ≤ 4) _ hpart.1 hpart.2).trans
      (interpolate_le (by norm_num) (by unfold partSize; positivity) hq)).trans ?_
    rw [partSize,Real.one_rpow,mul_one,add_zero,decay,Real.rpow_add (by positivity) _ (3/4)]
    have hc : 324*D ≤ C := le_max_right _ _
    calc _ = 324 * D * w^(1/100:ℝ) *
        (((2:ℝ)^k)^((ρ - 3/2) * r + 1/100) * ((2:ℝ)^k)^(3/4:ℝ)) := by ring
      _ ≤ _ := by gcongr

theorem Estimate.fourth (h : Estimate i j ν R ρ C) (hs : s ≤ 1) (hw : 1/R ≤ w) (hw' : w ≤ 1)
    (h₂ : 2 ≤ r) (h₃ : r ≤ 3) (hk : k ≤ Nat.log 2 R) {W : Type} [Fintype W] [DecidableEq W]
    {a : Fin r} {g : W → {l // l ≠ a} → SiteIn s w R} (hg : Function.Injective g)
    (M : Matrix (SiteIn s w R) W ℝ) (hle : ∀ x y, |M x y| ≤ |part i j ν R a g k x y|) :
    Schatten.norm 4 M ≤ C * w^(1/100:ℝ) * ((2:ℝ)^k)^decay ρ r :=
  (part_four_le hs hw' hg M hle).trans (h.positive hw h₂ h₃ hk a)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Zero
end
