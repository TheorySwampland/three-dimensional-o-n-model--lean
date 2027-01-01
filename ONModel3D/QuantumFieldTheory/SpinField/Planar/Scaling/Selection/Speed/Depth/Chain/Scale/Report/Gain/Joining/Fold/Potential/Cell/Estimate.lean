module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Whole

/-! The finite posterior differs from the projected next column by a scalar and an error small in the radius and the horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Update (Layers central vary)
open Chain.Scale.Report.Gain.Carrier (Decays)
open scoped Classical

open Meet.Green (discount discount_pos)
open Meet.Reading (positive Hilbert)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (advance)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Actual.Jet (Fields Laws Solvers Engine Stage Tame input following layers factor_pos maximum maximum_pos factor_le)
open Word.Arm (Sampling)
open Real (exp)
open scoped RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w₀ w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

set_option maxHeartbeats 900000

namespace Cell

variable (b : Actual.Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (h : Column l R β hc hκ hq hh D hN hs ξ Y F V T)

open Actual.Jet (next_weight point)
open Actual.Update.Ring (Step)
open Center (corrected)

variable (he : Screen ν η) (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


open Center (mean observe)
open Actual.Reverse (normAt)

def constant (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y : Fields X q) (F : Laws A X S) (V : Fields X q) (T : Laws A X S)
    (s : ℕ) (x : X) (i : ℕ) :=
  mean (positive (hq s (i+1)) hκ) (fun j => F s x j (i+1)) (whole hκ hq hc Y F V T s x i)

def Comparison (hκ : 0 < κ) (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (Y : Fields X q) (F : Laws A X S) (V : Fields X q) (T : Laws A X S)
    (s : ℕ) (x : X) (i n k M : ℕ) (e : ℝ) : Prop :=
  normAt (q s (i+1)) k
    (rows hκ hq hc Y F V T s x n i M - (observe (positive (hq s (i+1)) hκ) M (V s x n (i+1)) +
      constant hκ hq hc Y F V T s x i n • 1)) ≤ e

include b h he ht in
theorem estimate (n k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s, R s ≤ 2*i → ∀ M : ℕ,
      Comparison hκ hq hc Y F (corrected hκ hq F V) T s x i n (2*k) M
        (C * (discount γ (i-R s) * exp (-(d*(M:ℝ))) + exp (-(c*R s)))) := by
  obtain ⟨d,hd,hf⟩ := budget b h he ht n (2*k) (by omega)
  obtain ⟨a,ha,c,hc',C,hC,hr⟩ := error b h he ht n k hk
  refine ⟨d,hd,c,hc',fun γ hγ => ?_⟩
  obtain ⟨B,hB,hf⟩ := hf γ hγ
  refine ⟨B+C,add_pos hB hC,?_⟩
  filter_upwards [hf,hr] with s hf hr x hx i hi hR M
  refine (price_error (positive (hq s (i+1)) hκ) hk ha hd
    (constant hκ hq hc Y F (corrected hκ hq F V) T s x i n)
    (hf x hx i hi).2 (hr x hx i hi hR) M).trans ?_
  rw [mul_add,← mul_assoc]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC.le) (discount_pos _ _).le)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.le_succ _)) hd.le))) (Real.exp_pos _).le
      (mul_pos (add_pos hB hC) (discount_pos _ _)).le)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB.le) (Real.exp_pos _).le)

end Cell

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
end
