module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Terms
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Choice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! First choose one coefficient price and one positive decay rate.
The order of the exterior moment, the cost of pulling back the arm
and the aperture only affect the internal radii and onset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Filter Real Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Exchange
open scoped Classical Topology

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {α C : ℝ} {m k : ℕ} {K : Channel (width m) A}

set_option maxHeartbeats 1200000 in
theorem choose (ha : Growth ν α C) (hm : 1 < width m) (hc : Meet.Mixing.Interior K)
    (β : Group3 →* Equiv.Perm A) (lab : Fin 2 → A → ℝ) (M : ℝ) (k : ℕ) :
    ∃ σ > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ H₀ > (0:ℝ), Cost.Relative ν H₀ ∧
    ∃ Z ≥ (1:ℝ), (∀ i z, |lab i z| ≤ Z) ∧
    ∀ (ρ : Spacing) (D : ℝ), ∀ ε > (0:ℝ), ∀ χ > (0:ℝ), ∀ (A₀ : ℝ) (P : ℕ),
    ∃ p : Cost.Rate k, ∃ w : Expense.Price ν m p.high, ∃ e : ℝ,
      p.decay/2 = σ ∧ p.cap+2 = H ∧ Expense.exponent C M (2*Z) m ≤ p.cap ∧
      ∀ᶠ j : ℕ in atTop, Terms p j P Z (Cost.ratio C H₀ M (inner ρ)) e D A₀ ε χ ∧
        Exchange.Window.Project hc β p w Z e j ∧ w.Late j Z := by
  obtain ⟨H₀,hH,hrel⟩ := Cost.relative ha
  obtain ⟨Z,hZ,hz⟩ := Expense.marker_bound lab
  have hl : 0 < Real.log (width m)/2 := half_pos (Real.log_pos (Nat.one_lt_cast.mpr hm))
  obtain ⟨a,hₐ,e,he,hproj⟩ := Wedge.uniform ha k hl hc β
  let H := Expense.exponent C M (2*Z) m
  obtain ⟨d,hd,hde,_,hr⟩ := Cost.Rate.choose_small k m H hₐ he zero_lt_one
  refine ⟨d/2,half_pos hd,max 1 H+2,(le_max_left ..).trans (le_add_of_nonneg_right zero_le_two),
    H₀,hH,hrel,Z,hZ,hz,?_⟩
  intro ρ D ε hε χ hχ A₀ P
  obtain ⟨p,hd',ha',hl',hm',hc',hw,hD,hH'⟩ :=
    hr P (ε/(2*((k:ℝ)+1))) (by positivity) (2*(A₀+2))
  obtain ⟨w⟩ := Expense.price ha hm p.positive
  refine ⟨p,w,e,by rw [hd'],by rw [hH'],hc',?_⟩
  rw [← hd'] at hde hm'
  filter_upwards [terms p Z (Cost.ratio C H₀ M (inner ρ)) D hχ hD hl' hde hm',
    hproj p.high ha' w Z (zero_le_one.trans hZ),w.late Z] with j ht hv hlate
  exact ⟨ht,fun L Q => hv p.power hw L _ (exp_pos _) Q,hlate⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
