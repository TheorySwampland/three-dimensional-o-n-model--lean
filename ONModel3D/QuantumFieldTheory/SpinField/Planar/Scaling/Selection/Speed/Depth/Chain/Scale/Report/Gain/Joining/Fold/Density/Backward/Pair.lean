module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Local
import Mathlib.Tactic.Positivity

/-! Take common localization constants for the unmarked posterior and its marked variation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Update.Ring.Step ν hc (q s i) (q s (i+1)) η)

local notation "Z₀" => corrected hκ hq F V
local notation "p" => (fun s i => positive (hq s i) hκ)
local notation "U" => (fun s (x : X) i => point hκ (hq s) (Y s x) (F s x) i)
local notation "W" => (fun s (x : X) i => point hκ (hq s) (Z₀ s x) (T s x) i)

open WordJet (Direction)
open PowerSeries (coeff)
open Potential.Posterior (projection crop)
open Actual.Ancestor.Advance (weighted panel_read)

include b h hr ht

set_option maxHeartbeats 1200000 in
theorem paired (k t : ℕ) (ht' : 0 < t) :
    ∃ r P : ℕ, 2 ≤ r ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ {n M : ℕ} (hn : n ≤ M)
      {g : Word A n → Direction} {E : ℝ}, 0 ≤ E →
      Potential.Posterior.Envelope (q s i) k r E g → P*(1+n) ≤ M →
      let H := Potential.Posterior.Envelope (q s (i+1)) k t
        ((C*discount γ (i-R s)*E)*exp (-(2*c*M)))
      H (projection hc (p s i) (U s x i) (Nat.le_succ_of_le hn) g -
          crop (Nat.le_succ M) (projection hc (p s i) (U s x i) hn g)) ∧
      H (change hc (p s i) (U s x i) (W s x i) (Nat.le_succ_of_le hn) g -
          crop (Nat.le_succ M) (change hc (p s i) (U s x i) (W s x i) hn g)) := by
  obtain ⟨r,_,P,h₁,c,hc₁,h₃⟩ := Potential.Posterior.series b hr ht k t ht'
  obtain ⟨r',_,P',_,c',hc₂,h₄⟩ := bounds b h hr ht k t ht'
  refine ⟨max r r',max P P',h₁.trans (le_max_left ..),min c c'/2,half_pos (lt_min hc₁ hc₂),
    fun γ hγ => ?_⟩
  obtain ⟨C,hC,h₃⟩ := h₃ γ hγ
  obtain ⟨C',hC',h₄⟩ := h₄ γ hγ
  refine ⟨C+C',by positivity,?_⟩
  filter_upwards [h₃,h₄] with s h₃ h₄ x hx i hi n M hn g E hE hg hM
  have hh {B δ : ℝ} (hB : 0 < B) (hb : B ≤ C+C') (hd : min c c' ≤ δ) :
      B*discount γ (i-R s)*exp (-(δ*M))*E ≤
        ((C+C')*discount γ (i-R s)*E)*exp (-(2*(min c c'/2)*M)) := by
    rw [mul_right_comm _ _ E,two_mul,add_halves]
    have := discount_pos γ ((i:ℤ)-R s)
    exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb this.le) hE)
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))))
      (Real.exp_pos _).le (by positivity)
  constructor
  · exact ((h₃ x hx i hi (Nat.le_succ_of_le hn) hE
      (hg.mono le_rfl (le_max_left ..) le_rfl)).2 hn (Nat.le_succ M)
      ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hM)).mono le_rfl le_rfl
        (hh hC (le_add_of_nonneg_right hC'.le) (min_le_left ..))
  exact ((h₄ x hx i hi (Nat.le_succ_of_le hn) hE
    (hg.mono le_rfl (le_max_right ..) le_rfl)).2 hn (Nat.le_succ M)
    ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hM)).mono le_rfl le_rfl
      (hh hC' (le_add_of_nonneg_left hC.le) (min_le_right ..))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
