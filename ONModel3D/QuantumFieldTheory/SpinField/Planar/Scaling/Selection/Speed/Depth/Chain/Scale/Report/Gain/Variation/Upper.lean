module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Distance
import Mathlib.Tactic.Positivity

/-! Use the same polynomial weight at every accepted recentering.
The number of actual steps and the size of the surrounding cube
stay inside a fixed multiple of the logarithmic window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation

open Filter Real Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet (PositiveScale window)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {r : ℕ} {K : Channel (width r) A} {u : Letters A} {p q : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {w : ℕ → ℝ} {κ B C₀ σ : ℝ} {k J m N₀ : ℕ}

theorem upper (hc : Meet.Mixing.Interior K) (hκ : 0 < κ)
    (hp : Track l w K u p κ) (hq : Track l w K u q κ)
    (hw : PositiveScale l w) (hm : 0 < m) (D : Detector A X)
    (hk : 2 ≤ k) (hJ : k ≤ J)
    (hN : N₀ + 2 ≤ 2*J) (hN' : 3 ≤ (N₀:ℝ) * (conjExponent (k:ℝ) - 1))
    (hσ : 0 < σ) (hB : 0 < B) (hC₀ : 0 < C₀) (a : ℕ) :
    ∃ C > (0:ℝ), ∃ b : ℕ, ∀ L, ∀ᶠ s in sample l w m L,
      controls D p q (2*J) a σ (2*B) s →
      let R := 1 - log (price D p q s)
      let d := price D p q s ^ σ
      ∀ j : ℤ, (j.natAbs:ℝ) ≤ B * R →
      ∀ t : ℕ, (t:ℝ) ≤ B * R → (t:ℝ) ≤ C₀ * (1 - log d) →
      ∀ (b' : ℕ) (U : ℝ), 0 ≤ U →
        Tested hc hκ (q := shifted q s j) (fun i => hq.floor s.1.1 (s.1.2.val+j+i)) (shifted p s j)
          k N₀ b' t d C₀ U →
        strong k (max b b') p q s.1.1 (s.1.2.val+j) ≤ U + C*d^(7/4:ℝ) := by
  obtain ⟨C,hC,b,h⟩ := distance_control hc hκ J a hC₀
  refine ⟨C,hC,b,?_⟩
  intro L
  have hs := price_scale hp hq hw D m L
  filter_upwards [hs.pos,hs.zero.eventually_le_const one_pos,
    push hp hw hm D p q L hB,push hq hw hm D p q L hB] with s hs hu hp' hq' hcontrol
  intro R d j hj t ht ht' b' U hU htest
  have htime (i : ℕ) (hi : i < t) : (i:ℝ) ≤ B * R :=
    (Nat.cast_le.mpr hi.le).trans ht
  have hd : 0 < d := rpow_pos_of_pos hs _
  have hd' : d ≤ 1 := rpow_le_one hs.le hu hσ.le
  have hfinal := h (p := shifted p s j) (q := shifted q s j)
    (fun i => hp.floor s.1.1 (s.1.2.val+j+i)) (fun i => hq.floor s.1.1 (s.1.2.val+j+i))
    hk hJ hN hN' hd hd' hU ht'
    (fun i hi => ⟨hp' j hj i (htime i hi),hq' j hj i (htime i hi)⟩)
    (fun i hi => small hcontrol hj (htime i hi)) htest
  simpa only [strong,shifted,Nat.cast_zero,add_zero] using hfinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation
