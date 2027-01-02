module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Bound
import Mathlib.Tactic.Positivity

/-! Control the terminal derivative minus covariance, with arbitrary positive time growth chosen after fixing the test order. The bound is uniform even when the ambient time window is much longer than the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Jet (Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos discount_one)
open Fold.Potential.Posterior (crop)
open Word.Arm (Sampling)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp)
open Actual.Ancestor.Advance (panel_read weighted weighted_terms read_envelope)
open Backward (signed signed_terms signed_read)
open Reverse (Cost normAt)
open scoped Classical

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {N m n k H i s t j r a : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y W : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {x : X} {B D E : ℝ}
open Fold.Potential.Posterior (Envelope)
variable [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D₀ : Detector A X} {hN : D₀.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    (b : Jet.Series l R β hc hκ hq hh D₀ hN hs u w r₀ Y F)
    (h : Fold.Potential.Column l R β hc hκ hq hh D₀ hN hs ξ Y F W T)
    (hR : ∀ᶠ s in l, 0 < R s)
local notation "p₀" => q s (R s+t)
local notation "p₁" => positive (hq s (R s+t)) hκ
local notation "W₀" => panel_read hκ hq F s x (R s+t)
local notation "S₀" => signed_read T s x (R s+t)

include b h hR in
theorem result (k : ℕ) :
    ∃ r a : ℕ, 2 ≤ r ∧ ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ t ≤ R s,
        ∀ {n H : ℕ} (hn : n ≤ H) (hH : H ≤ S s)
          {g : Word A n → Direction} {V : Word A H → Direction} {D E : ℝ}, 0 < D → 1 ≤ E →
        (∃ v : Direction, Fold.Potential.Posterior.Envelope (q s (R s+t)) k r D
          (fun y => g y - v)) →
        Fold.Potential.Posterior.Envelope (q s (R s+t)) k r E V →
        |coeff k (defect hκ hq F T s x (R s+t) hn hH g V)| ≤ C*(1+H)^a*exp (γ*t)*D*E := by
  obtain ⟨r,a,hr,hc'⟩ := rows b h hR k
  refine ⟨2*r,a*2,by omega,fun γ hγ => ?_⟩
  obtain ⟨C,hC,hf⟩ := hc' (γ/2) (half_pos hγ)
  refine ⟨factor k * (((k:ℝ)+1)*C)^2,one_le_mul_of_one_le_of_one_le (factor_one k)
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) hC)),?_⟩
  filter_upwards [hf] with s hf x hx t ht n H hn hH g V D E hD hE hg hv
  have hb := one_le_mul_of_one_le_of_one_le hC
    (Real.one_le_exp_iff.mpr (mul_nonneg (half_pos hγ).le (Nat.cast_nonneg t)))
  exact (bound hκ hq (by omega : 0 < r) hb (hf x hx t ht) hn hH hD hE hg hv).trans_eq
    (factor_eq a H t k C γ D E)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
