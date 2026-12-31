module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip.Match
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Remove the cap from a bounded-test expansion. The resulting
price is on a common panel and on arbitrary high-moment tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip

open Finset Reference NonGaussian MeasureTheory
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Reverse (Cost)
open Actual.Update.Ring (Step Physical)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {η δ B T τ : ℝ}

theorem transfer (h : Physical ν η) (m n k a j L : ℕ) (hk : 0 < k)
    (hδ : 0 < δ) (hB : 0 < B) (hT : 0 < T) (hτ : 0 < τ) :
    ∃ b : ℕ, ∃ U > (0:ℝ), ∃ ε > (0:ℝ),
    ∀ {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {p u q z : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
      (hp : ∀ S x, 0 < entries p S x) (hu : ∀ S x, 0 < entries u S x)
      (hq : ∀ S x, 0 < entries q S x) (hz : ∀ S x, 0 < entries z S x)
      {s : ℕ} {F G : Reverse.Row A s} {H : Layers A} {y : ℝ},
      0 < y → y ≤ ε → y^(-τ) ≤ (s:ℝ) →
      Step ν hc q z η → K.push p = u → Decays q (order n k) δ 1 H →
      Dual.Priced q k a B F → Dual.Priced z k a B G → F 1 = G 1 →
      Near hp F a (y^(2*j+1)) → Near hu G a (y^(2*j+1)) →
      Expanded hc hp hq hz H n k (2*j+1) L T τ y →
      Cost q (2*order n k) b (U*y^j) (gap hc hq n H F G) := by
  obtain ⟨c,hc,C,hC,R,hr⟩ := outer h m n k a hk hδ hB
  let l := max (max L (reach n)) 1
  obtain ⟨ε,hε,hwin⟩ := windows a l R (2*j+1) hT hτ hc
  obtain ⟨b,hb⟩ := exists_nat_gt (((2*j:ℕ):ℝ)/τ)
  have hb' : ((2*j:ℕ):ℝ) ≤ τ*b := by
    rw [mul_comm τ]
    exact ((div_lt_iff₀ hτ).mp hb).le
  let V := 2+B+C+C*(2*(l:ℝ))^b
  have hV : 0 < V := by unfold V; positivity
  refine ⟨max (a+3*n) (max a (b+(a+3*n))),C+V,by positivity,min ε 1,
    lt_min hε zero_lt_one,?_⟩
  intro A _ _ _ _ p u q z K hi hp hu hq hz s F G H y hy hy' hs hh ht hH hF hG he hf hg hx
  obtain ⟨M,hw⟩ := hwin y hy ((le_min_iff.mp hy').1)
  obtain ⟨ha,hb⟩ := hr hi hq hz hh hH hF hG he
  have h₀ : Small (gap hi hq n H F G) (max a (b+(a+3*n))) (V*y^(2*j)) := by
    refine reserve hw hy ((le_min_iff.mp hy').2) hb' hC.le
      (show 0 ≤ 2+B+C by positivity) ha ?_
    intro r h₁ h₂ f hfx
    let N := M+l*r
    have hn : N ≤ s := Nat.cast_le (α := ℝ) |>.mp (h₂.trans hs)
    have hM : M ≤ N := Nat.le_add_right _ _
    have hv (a : ℕ) (h : a ≤ l) : a*r ≤ N :=
      (Nat.mul_le_mul_right _ h).trans (Nat.le_add_left _ _)
    have h₃ : r ≤ N := by simpa only [one_mul] using hv 1 (le_max_right _ _)
    exact matched hf hg ht hG hk hB.le hC.le hx
      (hw.lower.trans (Nat.cast_le.mpr hM)) h₂
      ((Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hM) hc.le))).trans hw.small)
      (hv L ((le_max_left _ _).trans (le_max_left _ _))) h₃ hn f hfx
      (hb N (hw.initial.trans hM) hn r
        (hv (reach n) ((le_max_right _ _).trans (le_max_left _ _))) h₃ f hfx)
  have ho : 0 < order n k := hk.trans_le (le_max_left _ _)
  have h₁ := upgrade hq ho hC.le (by positivity) (pow_pos hy j) ha h₀
  have h₂ : C*y^j+V*y^(2*j)/y^j = (C+V)*y^j := by
    rw [mul_comm 2 j,pow_mul,sq,← mul_assoc V,mul_div_cancel_right₀ _ (pow_ne_zero _ hy.ne'),add_mul C V]
  rwa [h₂] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Clip
end
