module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Compare.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Inset.Restore
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Subtract two errors modulo translations before dividing by the current comparison power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Compare

open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Overlap (Trial Setting Uniform excess)
open Filter Finset Reference MeasureTheory
open Meet (PositiveScale window)
open Meet.Reading (positive Hilbert)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects average Route)
open Chain.Scale.Report.Gain.Carrier.Spin.Drive (Adjacent ValidStep)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Chain.Scale.Report.Gain.Carrier.Relative (variation)
open Chain.Scale.Report.Gain.Carrier.Balance (Schedule)
open Update (Layers Invariant)
open Residual (slice after Rep)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "Time" => ℕ × ℤ

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A} {r : Route A (Word A m)}
    {μ : Schedule} {ν : ProbabilityMeasure Ω} {hc : Meet.Mixing.Interior K}
    {κ δ η ε : ℝ} {hκ : 0 < κ} {l : Filter ℕ} {y : ℕ → ℝ} {S : ℕ → ℕ}
    {p q : Time → Letters A} {hp : ∀ i, Lower (p i) κ} {hq : ∀ i, Lower (q i) κ}
    {hh : ∀ i, Homogeneous (q i)} {V : Time → Layers A} {N : ℕ} {D : Detector A X}
    {hN : D.sites ⊆ box N} {hs : ∀ s, N ≤ S s}

open Residual (scale_slice on_slice time_limit absorb_nat)
open Reverse (Cost)

variable {H : Time → Layers A} {F : ∀ s : Time, Reverse.Row A (S s.1)}
    {T : ∀ s : Time, Update.Power.Pair A (S s.1)} {k j n : ℕ} {B : ℝ}

open Actual.Stream
open Chain.Scale.Report.Gain.Carrier.Couple (Shifts)
open Residual (subinterval next_slice)

variable {U : Time → Layers A} {G : ∀ s : Time, Reverse.Row A (S s.1)}
    {Z : ∀ s : Time, Update.Power.Pair A (S s.1)}
    {b c d e : ℝ} {u v a M J t : ℕ}
open Chain.Scale.Report.Gain.Carrier.Balance (ApproxShifts NormLE)
open Chain.Scale.Report.Gain.Carrier.Spin.Sweep (absorb)
variable {i : ℕ}

omit [Nonempty A] in
theorem combine_errors {p : Letters A} {hh : Homogeneous p} {hp : ∀ S x, 0 < entries p S x}
    {X Y : Hilbert p} {P Q : Layers A} {D C E R A₀ : ℝ}
    (hk : 1 ≤ k) (hc : 0 < c)
    (h₁ : ApproxShifts hh hp (2*k) b R E (X+Y-summed p P))
    (h₂ : ApproxShifts hh hp (2*k) d A₀ C (X-summed p Q))
    (h₃ : Decays p (2*k) c D (P-Q))
    (hg : HasSum (fun r => (Hilbert.tests p).expand (box r) (Q r)) (summed p Q)) :
    ApproxShifts hh hp (2*k) (min b d) (R+A₀) (2*D+(E+C)) Y := by
  have ht := (h₁.mono (min_le_left b d) le_rfl le_rfl).sub
    (h₂.mono (min_le_right b d) le_rfl le_rfl) (by omega)
  have he := Residual.norm_difference hp hk hc h₃ hg
  rw [show summed p P - summed p Q = Y - (X+Y-summed p P - (X - summed p Q)) by abel] at he
  exact ht.perturb he (by omega)

theorem adjust (h : Setting ν δ hc β l y q S)
    (g : Signed hc β hκ l y hq hh S H F T j)
    (hj : n+3 ≤ j) (hM : 2 ≤ M) (hJ : 1 ≤ J) (hB : 0 < B)
    (hd : 0 < d) (hc' : 0 < c) (he : 0 < e)
    (hU : ∀ᶠ s in slice l y (B+1), Choice β (hh s) J n d b u (y s.1) (V s) (H s) (U s))
    (ht : ∀ᶠ s in slice l y B, Update.Power.Bound (q (after s)) (q s) (2*M) i a c
      (2*y s.1^(n+3)) (diff hc hκ hq S j H U G T s))
    (ha : ∀ᶠ s in slice l y B, ∀ hq' : K.push (q s) = q (after s),
      ApproxShifts (hh (after s)) (positive (hq (after s)) hκ) (2*M) e
        (y s.1^(-(v:ℝ))) (y s.1^(n+3))
        (fieldError hh hκ hq (H+U) s hq' -
          summed (q (after s)) (terms hc hκ hq S j s (Stream.full (S := S) H U G s)).1)) :
    ∃ f > (0:ℝ), ∃ v' : ℕ, ∀ᶠ s in slice l y B, ∀ hq' : K.push (q s) = q (after s),
      ApproxShifts (hh (after s)) (positive (hq (after s)) hκ) (2*M) f
        (y s.1^(-(v':ℝ))) (y s.1^2) (fieldError hh hκ hq (scaled y n U) s hq') := by
  obtain ⟨w,hw,r,hr⟩ := g.field M hM B hB
  have hy := scale_slice h.positive B
  refine ⟨min e w,lt_min he hw,n+(max v r+1),?_⟩
  filter_upwards [ht,ha,hr,g.converges B hB,hy.pos,hy.zero.eventually_le_const one_pos,
    Residual.rescale hy n 6,Inset.prices hy v r,
    hU.filter_mono (subinterval h.positive (le_add_of_nonneg_right zero_le_one)),
    (next_slice h.positive B).eventually hU] with s ht ha hr hg hy hu ht' hv h₀ h₁ hq'
  have hf := ha hq'
  rw [combine_field hκ hq hJ hd h₀ h₁ hq'] at hf
  have h₃ := combine_errors (by omega : 1 ≤ M) hc' hf (hr hq') ht.field hg
  have h₄ := Residual.scale_approx (by omega : 1 ≤ 2*M) (h₃.mono le_rfl hv le_rfl) (y s.1^n)⁻¹
  rw [Residual.cancel hy] at h₄
  rw [scaled_field]
  refine h₄.mono le_rfl le_rfl ((mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans ht')
  have hm := pow_le_pow_of_le_one hy.le hu hj
  linarith only [hm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Perturb.Compare
end
