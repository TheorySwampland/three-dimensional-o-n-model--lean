module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Truncate.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Shifted
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncate all reverse steps from either of the two central time indices. -/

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
theorem displaced (k : ℕ) :
    ∃ J₀ L₀ : ℕ, 2 ≤ J₀ ∧ 0 < L₀ ∧ ∀ J ≥ J₀, ∀ L ≥ L₀,
      ∃ J' a P : ℕ, 2 ≤ J' ∧ ∃ c > (0:ℝ), ∀ γ > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {z t M n : ℕ} (hn : n ≤ M) (hM : M ≤ S s),
      z ≤ 1 → z+t ≤ R s → t ≤ M → P*(1+n) ≤ M →
      ∀ {G : ℕ → Word A M → Direction} {g₀ : Word A n → Direction} {H : ℝ}, 0 < H →
      G 0 = crop hn g₀ →
      BoundedJet (table (q s (R s+z)) (positive (hq s (R s+z)) hκ) (box M)) k J' H (G 0) →
      Spatial.Evolves hc hκ hq Y F s x (R s+z) t G →
      ∀ i < t, |reading hκ hq F (fun v => R v+z) s x k hM G (i+1) - reading hκ hq F (fun v => R v+z) s x k hM G i| ≤
        C*(1+M)^a*H*exp (γ*t-c*M) := by

  obtain ⟨J₀,a,P,hJ,c,hc',h⟩ := offset b hr ht k
  refine ⟨J₀,2*P+1,hJ,by omega,fun J hj L hL => ?_⟩
  obtain ⟨J',e,Q,hJ',d,hd,h'⟩ := Spatial.shifted b hr ht hm he hη k J L
    (hJ.trans hj) (by omega)
  refine ⟨J',a+e,max Q (2*P),hJ',min c d,lt_min hc' hd,fun γ hγ => ?_⟩
  obtain ⟨B,hB,h⟩ := h (γ/2) (half_pos hγ)
  obtain ⟨C,hC,h'⟩ := h' (γ/2) (half_pos hγ)
  refine ⟨2*B*C,by positivity,?_⟩
  filter_upwards [h,h'] with s h h' x hx z t M n hn hM h₁ hz ht' hP G g₀ H hH h₀ hg hG i hi
  have hQ := (Nat.mul_le_mul_right _ (le_max_left Q (2*P))).trans hP
  have h₂ : 2*P ≤ M := (le_max_right Q (2*P)).trans
    ((Nat.le_mul_of_pos_right _ (by omega : 0 < 1+n)).trans hP)
  have hu := h' x hx hn h₁ hz ht' hQ hH.le h₀ hg hG
  refine le_trans ?_ (absorb hB hC hH a e M t)
  exact h x hx hM h₁ hz (clearance hL h₂) hj (by positivity) (by positivity) hG hu i hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Truncate
end
