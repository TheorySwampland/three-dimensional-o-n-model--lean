module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strict local estimate extends to any test with one controlled local approximation.
Use the posterior itself to propagate the difference at full width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open PowerSeries (coeff)
open Jet (layers)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential.Posterior (crop)

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w₀ : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w₀ r₀ Y F)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)


variable {s i M t r a j e : ℕ} {x : X} {g : Word A n → Direction} {f : Word A M → Direction}
    {B C V H E γ c : ℝ}

local notation "p" => q s (i+1)
local notation "p'" => q s (i+1+1)
local notation "rv" => Posterior.reverse hκ hq hc Y F s x (i+1)
local notation "w" => fun d => layers hκ (hq s) (Y s x) d (i+1)
local notation "δ" => discount (γ/2) (((i:ℤ)+1)-R s)
local notation "read" => panel_read hκ hq F s x

set_option maxHeartbeats 900000 in
omit [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem step (hn : n ≤ M) (hM : M ≤ S s) (hr : 0 < r)
    (hB : 1 ≤ B) (hC : 0 < C) (hV : 0 < V) (hH : 0 ≤ H) (hE : 0 < E) (hγ : 0 < γ)
    (hleft : ∀ d < k, Reverse.Cost p r a (B*discount (γ/2) ((i:ℤ)-R s)) (F s x d (i+1)))
    (hright : ∀ d < k, Reverse.Cost p' r a (B*δ) (F s x d (i+1+1)))
    (hl : |coeff k (read (i+1) (hn.trans hM) g) -
      coeff k (read (i+1+1) hM (rv hn g))| ≤
        C*discount γ (((i:ℤ)+1)-R s)*exp (-(c*M))*E)
    (hd : Posterior.Envelope p k r H (f - crop hn g))
    (hv : Posterior.Envelope p' k r (V*δ*(1+M)^e*H)
      (rv (le_refl M) (f - crop hn g))) :
    |coeff k (read (i+1) hM f) - coeff k (read (i+1+1) hM
      (nextTest hc (positive (hq s (i+1)) hκ) w f))| ≤
    price k B C V γ * discount γ (((i:ℤ)+1)-R s) * (1+M)^(a+e)*(H+exp (-(c*M))*E) := by
  have h₁ := read_difference (hκ := hκ) (hq := hq) (F := F) (s := s) (x := x) (i := i+1) hr
    (one_le_mul_of_one_le_of_one_le hB (Meet.Green.discount_one (half_pos hγ).le _)) hleft hM hd
  rw [read_crop] at h₁
  rw [← next_difference] at hv
  have h₂ := read_difference (hκ := hκ) (hq := hq) (F := F) (s := s) (x := x) (i := i+1+1) hr
    (one_le_mul_of_one_le_of_one_le hB (Meet.Green.discount_one (half_pos hγ).le _)) hright hM hv
  rw [abs_sub_comm] at h₂
  rw [mul_assoc _ (exp _) E] at hl
  refine le_trans ?_ (combine hB hC hV hH (mul_pos (Real.exp_pos _) hE).le hγ i (R s) M k a e)
  exact (abs_sub_le _ _ _).trans (add_le_add
    ((abs_sub_le _ _ _).trans (add_le_add h₁ hl)) h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
