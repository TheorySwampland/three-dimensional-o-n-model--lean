module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Terminal.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Time.Shift
import Mathlib.Tactic.Positivity

/-! Estimate the terminal defect of every actual reverse recursion by a polynomial in both boxes times exponential decay in its duration. -/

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
open Fold.Potential.Cell (value)
open Fold.Potential.Center (corrected)
open Meet.Taylor (table)
open Actual.Ancestor (BoundedJet)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ε : ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hd : ε ≤ (Ancestor.Decay.actual hν).choose)
    (hw : Interior.Windows l ν hc q κ ε (Ancestor.Decay.actual hν).choose_spec.2.choose R)
    (ho : (0:Site) ∉ K.cell) (hm : 0 < m)

set_option maxHeartbeats 900000 in
include b h hR hν hd hw ho hm in
theorem run (k : ℕ) :
    ∃ J a d : ℕ, 2 ≤ J ∧ ∃ c > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l,
      ∀ x, ‖x‖ ≤ 1 → ∀ {t n z v H : ℕ} (hn : n ≤ H) (hH : H ≤ S s)
        (hv : z+v ≤ H), t ≤ R s → t ≤ n → 4 ≤ n →
      ∀ G : ℕ → Word A n → Direction,
        BoundedJet (table (q s (R s)) (positive (hq s (R s)) hκ) (box n)) k J 1 (G 0) →
        Ancestor.Spatial.Evolves hc hκ hq Y F s x (R s) t G →
        |coeff k (defect hκ hq F T s x (R s+t) hn hH (G t)
          (Spread.packet hv (value hκ hq (corrected hκ hq F W) s x (R s+t) v)))| ≤
          C*(1+H)^a*(1+n)^d*(1+(box z).card)*exp (-(c*t)) := by
  obtain ⟨r,a,hr,h₀⟩ := result b h hR k
  obtain ⟨J,d,hJ,c,hc',h₁⟩ := Ancestor.Advance.Time.shift b hν hd hw ho hm k r hr
  have hγ : 0 < c/4 := by positivity
  obtain ⟨C,hC,h₀⟩ := h₀ (c/4) hγ
  obtain ⟨B,hB,h₁⟩ := h₁ (c/4) hγ
  obtain ⟨V,hV,h₂⟩ := translated b h k r hr hγ
  refine ⟨J,a,d,hJ,c/4,hγ,C*B*V,
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC hB) hV,?_⟩
  filter_upwards [h₀,h₁,h₂] with s hp ht hv x hx t n z v H hn hH hz hR' ht' h₄ G hG hE
  have ht₀ := ht x hx (z := 0) (t := t) (M := n) (Nat.zero_le _) (by simpa using hR')
    ht' h₄ G 1 one_pos
  simp only [Nat.add_zero] at ht₀
  have hcost := Fold.Potential.Posterior.from_jet (positive (hq s (R s+t)) hκ)
    (by omega : 0 < r) ((ht₀ hG hE t le_rfl).2)
  have hB' : 0 < B := zero_lt_one.trans_le hB
  refine (hp x hx t hR' hn hH (g := G t)
    (D := B*(1+n)^d*1*exp (c/4*t-c*t)) (by positivity) (volume_one z hV hγ t)
    ⟨_,hcost⟩ (hv x hx t hR' hz)).trans_eq (rate C B V c H n z t a d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Terminal
end
