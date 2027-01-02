module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Run
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Threshold

/-! The measured terminal discrepancy decays to any prescribed exponential precision. The required input moment does not depend on that precision or the duration multiplier. -/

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
    {N m n k H i s t r a : ℕ}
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
    {j : ℕ → ℕ}
open Fold.Potential.Cell (value)
open Fold.Potential.Center (corrected)
open Meet.Taylor (table)
open Actual.Ancestor (BoundedJet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hd : ε ≤ (Ancestor.Decay.actual hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Ancestor.Decay.actual hν).choose_spec.2.choose R)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m)
    (hW : Scope.Window l (Scope.scale j) R S)

open Scope (scale)
open Actual.Ancestor.Shift.Scale (radius)

set_option maxHeartbeats 900000 in
include b h hν hd hw ho hm hW in
theorem decay (k e : ℕ) :
    ∃ J : ℕ, 2 ≤ J ∧ ∀ M : ℕ, ∃ D₁ : ℕ, ∀ D ≥ D₁, ∀ᶠ s in l,
      let n := radius (scale j) (e+2) s
      let z := radius (scale j) (e+4) s
      let H := z+j s^2
      let t := D*j s
      ∀ x, ‖x‖ ≤ 1 → ∀ (hn : n ≤ H) (hH : H ≤ S s) (G : ℕ → Word A n → Direction),
        BoundedJet (table (q s (R s)) (positive (hq s (R s)) hκ) (box n)) k J 1 (G 0) →
        Ancestor.Spatial.Evolves hc hκ hq Y F s x (R s) t G →
        |coeff k (defect hκ hq F T s x (R s+t) hn hH (G t)
          (Spread.packet (show z+j s^2 ≤ H from le_rfl)
            (value hκ hq (corrected hκ hq F W) s x (R s+t) (j s^2))))| ≤
          exp (-(M:ℝ)*j s) := by
  have hR : ∀ᶠ s in l, 0 < R s := by
    filter_upwards [Scope.starts hW 0] with s hs
    simpa only [Nat.cast_zero,zero_mul,Nat.cast_pos] using hs
  obtain ⟨J,a,d,hJ,c,hc',C,hC,hf⟩ := run b h hR hν hd hw ho hm k
  refine ⟨J,hJ,fun M => ?_⟩
  obtain ⟨P,hP⟩ := threshold (volume hW.live (zero_le_one.trans hC) e a d) hc' M
  refine ⟨P,fun D hD => ?_⟩
  filter_upwards [hf,hP D hD,duration hW e D] with s hs hp ht
  intro n z H t x hx hn hH G hG hE
  exact (hs x hx hn hH (show z+j s^2 ≤ H from le_rfl)
    ht.1 ht.2.1 ht.2.2 G hG hE).trans hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
