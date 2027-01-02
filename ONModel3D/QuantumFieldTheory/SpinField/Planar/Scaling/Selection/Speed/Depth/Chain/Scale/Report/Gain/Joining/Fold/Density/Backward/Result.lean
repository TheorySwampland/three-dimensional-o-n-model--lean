module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Backward.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Center.Reverse
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The signed column obeys the reverse equation on finite local tests with an exponentially small cutoff error. -/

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

def signed_read (T : Laws A X S) (s : ℕ) (x : X) (i : ℕ)
    {n : ℕ} (hn : n ≤ S s) (g : Word A n → Direction) :=
  signed (fun j => T s x j i) (crop hn g)

include b h hr ht

set_option maxHeartbeats 2300000 in
set_option maxRecDepth 4096 in
theorem result (k : ℕ) :
    ∃ r P : ℕ, 2 ≤ r ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ L > (0:ℝ), ∀ᶠ s in l,
      ∀ x : X, ‖x‖ ≤ 1 → ∀ i < 2*R s, ∀ {n M : ℕ} (hn : n ≤ M) (hm : M ≤ S s),
      P*(1+n) ≤ M → ∀ {g : Word A n → Direction} {E : ℝ}, 0 < E →
      Potential.Posterior.Envelope (q s i) k r E g →
      |coeff k (signed_read T s x i (hn.trans hm) g) -
        (coeff k (signed_read T s x (i+1) hm (projection hc (p s i) (U s x i) hn g)) +
         coeff k (panel_read hκ hq F s x (i+1) hm
           (change hc (p s i) (U s x i) (W s x i) hn g)))| ≤
        L*discount γ (i-R s)*exp (-(c*M))*E := by
  obtain ⟨t,a,ht',h₁⟩ := costs b h (k+1)
  have ht₀ : 0 < t := by omega
  obtain ⟨r,P,h₀,c,hc',h₂⟩ := paired b h hr ht k t ht₀
  refine ⟨r,P,h₀,c,hc',fun γ hγ => ?_⟩
  obtain ⟨B,hB,h₁⟩ := h₁ (γ/2) (half_pos hγ)
  obtain ⟨C,hC,h₂⟩ := h₂ (γ/2) (half_pos hγ)
  let L := 2*(((k:ℝ)+1)*(C*(B*(2^a*Reverse.mass a c))))
  have hL : 0 ≤ L := by
    have := Reverse.mass_nonneg a c
    have := zero_le_one.trans hB
    unfold L
    positivity
  refine ⟨L+1,by positivity,?_⟩
  filter_upwards [ht,h₁,h₂,(eventually_all_finset (range (k+1))).mpr
    (fun j _ => Potential.Center.reverse h j)] with s ht h₁ h₂ he x hx i hi n M hn hm hP g E hE hg
  have hw := (ht i hi).push
  have hb := one_le_mul_of_one_le_of_one_le hB
    (Meet.Green.discount_one (half_pos hγ).le ((i:ℤ)-R s))
  have hp := discount_pos (γ/2) ((i:ℤ)-R s)
  refine (localize hc hκ (hq s) (Y s x) (F s x) (Z₀ s x) (T s x) i hw
    (fun j hj => he j (mem_range_succ_iff.mpr hj) x i hi hw) ht₀ hb
    (show 0 < C*discount (γ/2) (i-R s)*E by positivity) hc' le_rfl
    (fun j hj => h₁ x hx i hi j (Nat.lt_succ_of_le hj)) hn hm g
    (fun j hj _ h => h₂ x hx i hi h hE.le hg (hP.trans hj))).trans ?_
  have hd : discount γ ((i:ℤ)-R s) =
      discount (γ/2) ((i:ℤ)-R s) * discount (γ/2) ((i:ℤ)-R s) := by
    rw [discount,discount,← Real.exp_add]
    congr 1
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (show L ≤ L+1 from le_add_of_nonneg_right zero_le_one)
      (discount_pos γ _).le) (Real.exp_pos _).le) hE.le)
  rw [hd]
  unfold L
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
