module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Enlarge.Price
import Mathlib.Tactic.Positivity

/-! At every interior step of the physical run, enlarging the prediction box costs an exponentially small error. The rate is uniform in the new box size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Enlarge

open Filter Finset MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Green (discount discount_pos)
open Meet.Reading (positive)
open Recovery.Letter.Restart.Symmetry (Group3)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Actual.Ancestor (BoundedJet reverse_projection)
open Actual.Jet (Fields Laws Solvers input point)
open Word.Arm (Sampling)
open Real (exp)
open scoped Classical Topology
open Actual.Update.Ring (Step)
open Recovery.Letter (Word)
open WordJet (Direction)
open Meet.Taylor (table kernel)
open Recovery.Layer.Band.Tree (combine le_combine)
open Fold.Potential.Posterior (crop projection)
open Actual.Ancestor.Marginal.Grade (quotient mean)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {M N n k r s i z t m L P : ℕ} {K : Channel (width m) A} {κ r₀ : ℝ}
    {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ}
    {S : ℕ → ℕ} {Y : Fields X q} {F : Laws A X S} {x : X}
    {g : Word A n → Direction} {f : Word A M → Direction}
    {G : ℕ → Word A M → Direction} {D E : ℝ}
variable [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {β : Group3 →* Equiv.Perm A} {N₀ : ℕ}
    {D₀ : Detector A X} {hN : D₀.sites ⊆ box N₀} {u : ∀ n, Sampling X (n+1)}
    {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R : ℕ → ℕ} {hs : ∀ s, N₀ ≤ S s}
    {w : Solvers q S X} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η ε : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D₀ hN hs u w r₀ Y F)
    (hr : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in l, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (hm : 0 < m) (he : Ancestor.Spatial.Supported ν ε) (hη : η ≤ ε)

set_option maxHeartbeats 1250000 in
include b hr ht hm he hη in
theorem result (k r : ℕ) (hr' : 2 ≤ r) :
    ∃ J a P : ℕ, 2 ≤ J ∧ ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
    ∀ x, ‖x‖ ≤ 1 → ∀ {t M n : ℕ} (hn : n ≤ M), t ≤ R s → t ≤ M → P*(1+n) ≤ M →
      ∀ {G : ℕ → Word A M → Direction} {g₀ : Word A n → Direction} {H : ℝ}, 0 < H →
      G 0 = crop hn g₀ →
      BoundedJet (table (q s (R s)) (positive (hq s (R s)) hκ) (box M)) k J H (G 0) →
      Ancestor.Spatial.Evolves hc hκ hq Y F s x (R s) t G → ∀ i < t, ∀ {N} (hM : M ≤ N),
      Fold.Potential.Posterior.Envelope (q s (R s+i+1)) k r
        (C*(1+M)^a*H*exp (2*t-c*M))
        (Fold.Potential.Posterior.reverse hκ hq hc Y F s x (R s+i) hM (G i) -
          crop hM (G (i+1))) := by
  have hr₀ : 0 < r := by omega
  obtain ⟨r',a,P,hr₁,c,hc',h₀⟩ := Fold.Potential.Posterior.series b hr ht k r hr₀
  obtain ⟨B,hB,h₀⟩ := h₀ 1 one_pos
  let L := 2*P+1
  have hL : 0 < L := Nat.succ_pos _
  obtain ⟨J,a',Q,hJ,d,hd,h₁⟩ :=
    Ancestor.Spatial.shifted_envelopes b hr ht hm he hη k r' L hr₁ hL
  obtain ⟨D,hD,h₁⟩ := h₁ 1 one_pos
  refine ⟨J,a+a',max Q (2*P),hJ,min c d,lt_min hc' hd,max 1 (3*B*D),le_max_left ..,?_⟩
  filter_upwards [h₀,h₁] with s h₀ h₁ x hx t M n hn hR htM hP G g₀ H hH hinit hG hE i hi N hM
  have hi' : R s+i < 2*R s := by omega
  have hm₀ : Q*(1+n) ≤ M := (Nat.mul_le_mul_right _ (le_max_left Q (2*P))).trans hP
  have hm₁ : 2*P ≤ M := (Nat.le_mul_of_pos_right _ (by omega : 0 < 1+n)).trans
    ((Nat.mul_le_mul_right _ (le_max_right Q (2*P))).trans hP)
  have hsmall := Nat.div_le_self M L
  obtain ⟨g,hg,hg'⟩ := h₁ x hx hn (z := 0) zero_le_one (by simpa using hR) htM
    hm₀ hH.le hinit hG hE i hi.le
  simp only [Nat.add_zero,one_mul] at hg hg'
  have hD' := zero_lt_one.trans_le hD
  have hf (N : ℕ) (hM : M ≤ N) :=
    (h₀ x hx _ hi' hM (by positivity) hg').1
  have hw := (h₀ x hx _ hi' (hsmall.trans hM) (by positivity)
    (hg.mono le_rfl (by omega : r' ≤ 2*r') le_rfl)).2 hsmall hM (room hm₁)
  rw [step hE hi]
  exact (split hr₀ hsmall hM (hf _ hM) (hf _ le_rfl) hw).mono le_rfl le_rfl
    (estimate hB hD hH hi.le (R s) a a' M c d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Enlarge
end
