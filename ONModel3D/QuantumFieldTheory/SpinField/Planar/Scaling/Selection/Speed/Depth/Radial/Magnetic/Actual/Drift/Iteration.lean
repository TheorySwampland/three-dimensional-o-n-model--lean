module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset.Series
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bootstrap translation accuracy at the same truncation, paying
one order of smallness at each nonlinear return. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

variable {l : Filter ℕ} {L R S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    {V W : ∀ s, ℕ → Reverse.Row A (S s)} {a : ℕ → ℝ}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Update.Dual (Priced reading)
open Update.Ring (input input_two input_le span)
open Update (Layers posterior)
open Integrability (Strong tariff tariff_nonneg budget_le rough_le)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Jet (Panel Tame following)

variable {X : Type} [NormedAddCommGroup X] {κ η : ℝ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hν : IsFreeBoundaryState betaChi ν} {U : Panel A X S}
    {x : ℕ → X} {Z : ℕ → ℕ → Letters A}

open Update.Power (Pair extract)
open Actual.Polynomial (nonlinear leading curve_eq pieces part tail)
open Jet (curve)
variable [Nonempty A] {t : ℕ → ℝ}

open Jet (Fields Laws Solvers Series)
open Recovery.Letter.Restart.Symmetry (Group3)
open Word.Arm (Sampling)

variable [NormedSpace ℝ X] {β : Group3 →* Equiv.Perm A}
    {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {D' : Detector A X} {hN : D'.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {hs : ∀ s, N ≤ S s} {ρ : ℝ} {Y : Fields X q} {F' : Laws A X S}
    {w : Solvers q S X}


set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4096 in
theorem iteration (hw : Frame l L R S q hκ hc hν η)
    (h : Series l R β hc hκ hq hh D' hN hs u w ρ Y F')
    (hg : ∀ n, Strong l R (fun s => 2*R s+1) q (fun s x i => F' s x n i))
    (hx : ∀ᶠ s in l, ‖x s‖ ≤ 1)
    (ht : ∀ᶠ s in l, |t s| ≤ gain (-1) (L s))
    (hj : j ≤ n)
    (hb : Small m l L R q j (fun s => Polynomial.row (F' s (x s)) n (t s))) :
    Stable 1 l L R q j (fun s => Polynomial.row (F' s (x s)) n (t s)) := by
  have ht' := ht.mono fun s h => h.trans (by
    unfold gain
    exact Real.exp_le_one_iff.mpr (by simp))
  let V (s : ℕ) := Polynomial.row (F' s (x s)) n (t s)
  let U := Jet.input hκ hw.lower Y F'
  let G : Panel A (X × ℝ) S :=
    fun s x i => leading (fun k => U k s x.1 i) n x.2
  let z := fun s => (x s,t s)
  have hz : ∀ᶠ s in l, ‖z s‖ ≤ 1 := by
    filter_upwards [hx,ht'] with s hx ht
    exact max_le hx (by rw [Real.norm_eq_abs]; exact ht)
  have h₀ (k : ℕ) (_ : k < n) : Tame l R q (following q) (U k) :=
    (h.stage k).tame h.built
  have h₁ (k : ℕ) := Offset.series hw h hg k
  have h₂ : Tame l R q (following q) G := Polynomial.leading_tame h₀
  have h₃ : Rough l L R (following q) (fun s i => V s (i+1)) := by
    have he := (Rough.of_tame hw h₂ hz).scale ht'
    have hV : (fun s i => V s (i+1)) = (fun s i => t s • (G s (z s) i).2) := by
      funext s i
      exact (head_eq hκ (hw.lower s) (Y s (x s)) (F' s (x s)) i n (t s)).2
    rwa [hV]
  let T (s i : ℕ) := nonlinear hc (positive (hw.lower s i) hκ)
    (positive (hw.lower s (i+1)) hκ) (S s)
  let rem := fun s i => (tail (fun k => U k s (x s) i) (T s i) n n (t s)).2
  have h₄ : Stable (width m) l L R q (0+((n+1:ℕ):ℝ))
      (fun s i => t s^(n+1) • rem s i) :=
    ((high hw h₀ (fun k _ => (hg k).shift) (fun k _ => (h₁ k).shift hw.top)
      hx ht').grid hw.top m).power ht _
  induction j with
  | zero =>
    rw [Nat.cast_zero]
    exact Stable.sum (J := univ)
      (U := fun (k : Fin n) s i => t s^(k.val+1) • F' s (x s) k.val i) hw.top
      (fun k _ => (baseline hw.top (h₁ k) hx).contract ht' _)
  | succ j ih =>
    have he : (j:ℝ) ≤ ((j+1:ℕ):ℝ) := Nat.cast_le.mpr (Nat.le_succ j)
    have hi := ih (by omega) (hb.lower he)
    have h₅ := pieces_term hw h₂ hz h₃ (hi.shift hw.top) ht n
    have h₆ := h₅.sub (h₄.lower (by rw [zero_add]; exact_mod_cast (by omega : j+1 ≤ n+1))) hw.top
    have h₇ := h₆.add (average_term hw h₂ hz ht (le_refl 1) j) hw.top
    rw [Nat.cast_succ] at hb ⊢
    refine transport hw hb h₇ h₃ (fun B => ?_)
    filter_upwards [hw.step,hw.time B,Polynomial.Series.equations h n] with s hs ht he i hi f
    exact identity hc hκ (hw.lower s) (Y s (x s)) (F' s (x s)) i n (t s)
      (hs i (ht i hi)).1.push ((he _ _).2.1 i (ht i hi)) f

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
