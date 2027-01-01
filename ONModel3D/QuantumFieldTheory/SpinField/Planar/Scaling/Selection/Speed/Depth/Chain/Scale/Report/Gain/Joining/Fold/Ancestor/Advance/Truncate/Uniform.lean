module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Centered
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the rate after the spatial decay is known. Since the segment fits in the
box, the resulting estimate no longer contains the time horizon. -/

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


variable (hm : 0 < m) (he : Spatial.Supported ν ε) (hη : η ≤ ε)

set_option maxHeartbeats 1100000 in
include b hr ht hm he hη in
theorem uniform (k : ℕ) :
    ∃ J₀ L₀ : ℕ, 2 ≤ J₀ ∧ 0 < L₀ ∧ ∀ J ≥ J₀, ∀ L ≥ L₀,
      ∃ J' a P : ℕ, 2 ≤ J' ∧ ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {t M n : ℕ} (hn : n ≤ M) (hM : M ≤ S s),
      t ≤ R s → t ≤ M → P*(1+n) ≤ M →
      ∀ {G : ℕ → Word A M → Direction} {g₀ : Word A n → Direction} {H : ℝ}, 0 < H →
      G 0 = crop hn g₀ →
      BoundedJet (table (q s (R s)) (positive (hq s (R s)) hκ) (box M)) k J' H (G 0) →
      Spatial.Evolves hc hκ hq Y F s x (R s) t G →
      ∀ i < t, |reading hκ hq F R s x k hM G (i+1) - reading hκ hq F R s x k hM G i| ≤
        C*(1+M)^a*H*exp (-(c*M)) := by

  obtain ⟨J₀,L₀,hJ,hL,h⟩ := centered b hr ht hm he hη k
  refine ⟨J₀,L₀,hJ,hL,fun J hj L hl => ?_⟩
  obtain ⟨J',a,P,hJ',c,hc',h⟩ := h J hj L hl
  obtain ⟨C,hC,h⟩ := h (c/2) (half_pos hc')
  refine ⟨J',a,P,hJ',c/2,half_pos hc',C,hC,?_⟩
  filter_upwards [h] with s h x hx t M n hn hM hz ht' hP G g₀ H hH h₀ hg hG i hi
  refine (h x hx hn hM hz ht' hP hH h₀ hg hG i hi).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
  linarith only [mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht' : (t:ℝ) ≤ M) hc'.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
