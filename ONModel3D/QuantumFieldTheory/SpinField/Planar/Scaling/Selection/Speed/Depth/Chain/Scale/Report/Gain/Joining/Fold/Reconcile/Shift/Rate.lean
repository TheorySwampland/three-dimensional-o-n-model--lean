module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Shift.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose the calibration precision after fixing a maximum number of template legs. The extra five powers of the forecast bound are included in the choice of radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift

open Critical Filter Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Exchange
open Relay.Positive (Terms terms)
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {α C : ℝ} {m : ℕ} {K : Channel (width m) A}

set_option maxHeartbeats 1400000 in
theorem rate (ha : Growth ν α C) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (lab : Fin 2 → A → ℝ) (M : ℝ) (k P : ℕ) (ρ : Spacing)
    (fee bound : ℝ → ℝ → ℝ)
    (hbound : ∀ d c, 0 < d → 0 < c → 0 < bound d c) :
    ∃ H > (0:ℝ), Cost.Relative ν H ∧ ∃ Z ≥ (1:ℝ), (∀ i z, |lab i z| ≤ Z) ∧
    ∃ p : Cost.Rate k, ∃ w : Expense.Price ν m p.high, ∃ e : ℝ,
      Expense.exponent C M (2*Z) m ≤ p.cap ∧
      fee p.decay p.cap ≤ p.power ∧ p.low ≤ bound p.decay p.cap ∧
      ∀ᶠ j : ℕ in atTop, Terms p j P Z (Cost.ratio C H M ρ) e 1 (P*p.cap) 1 1 ∧
        Exchange.Window.Project hc β p w Z e j ∧ w.Late j Z ∧ Bundle.Small p P j := by
  obtain ⟨H,hH,hrel⟩ := Cost.relative ha
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound lab
  have hl : 0 < Real.log (width m)/2 := half_pos (Real.log_pos (Nat.one_lt_cast.mpr hm))
  obtain ⟨a,hₐ,e,he,hproj⟩ := Wedge.uniform ha k hl hc β
  let B := Expense.exponent C M (2*Z) m
  obtain ⟨d,hpos,hde,_,hr⟩ := Cost.Rate.choose_small k m B hₐ he zero_lt_one
  obtain ⟨p,hd,ha',hl',hm',hc',hw,hD,hB⟩ :=
    hr (P+5) (min (bound d (max 1 B)) (1/(2*((k:ℝ)+1))))
      (lt_min (hbound _ _ hpos (zero_lt_one.trans_le (le_max_left ..))) (by positivity))
      (max (fee d (max 1 B)) (2*(P*max 1 B+2)))
  obtain ⟨w⟩ := Expense.price ha hm p.positive
  obtain ⟨hlb,hl'⟩ := le_min_iff.mp hl'
  obtain ⟨hf,hD⟩ := max_le_iff.mp hD
  refine ⟨H,hH,hrel,Z,hZ,hz,p,w,e,hc',by rw [hd,hB]; exact hf,by rw [hd,hB]; exact hlb,?_⟩
  have hD' : 2*(P*p.cap+2) ≤ p.power := by rw [hB]; exact hD
  rw [← hd] at hde hm'
  have h₁ : 8*((P:ℝ)+6)*p.low ≤ p.decay := by
    rw [Nat.cast_add,Nat.cast_ofNat] at hm'
    linarith only [hm']
  have h₂ : 8*((P:ℝ)+1)*p.low ≤ p.decay := by linarith only [h₁,p.low_pos]
  filter_upwards [terms p Z (Cost.ratio C H M ρ) 1 zero_lt_one hD' hl' hde h₂,
    hproj p.high ha' w Z (zero_le_one.trans hZ),w.late Z,Bundle.small p h₁ hD']
    with j ht hv hlate hs
  exact ⟨ht,fun L Q => hv p.power hw L _ (exp_pos _) Q,hlate,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Shift
end
