module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Uncut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Replacement.Observed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the original annuli in the distant case. Otherwise select the unique near leg, move its annulus, and reserve the full magnetic unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Network Reference TreeJet WordJet
open Network.Flow.Mark (Book)
open Survey (Index shell thickness)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k : ℕ} {S : Finset Site} {c : Site}
    {U : ℤ → Reference.Expansion ℕ A X} {K : Channel (width m) A}
    {p : List Signal.Mark} {mark : Fin 2 → A → ℝ}
local notation "Y₀" => shell m g (thickness 4 j)

variable {n D r : ℕ} {W C σ δ H Z ε : ℝ}
    (hb : Baseline U s (-(j:ℤ)))
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (x y : X)
local notation "Q₀" => TreeJet.table hb S x
local notation "Z₀" => Relay.center Q₀ (V x y ∘ crop hv)
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "u₀" => magnetic T₀ U s j V x y c
local notation "zone₀" => (StatisticalMechanics.move c (box r) : Set Site)ᶜ

open Meet.Mixing (mean)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {v : Letters A} {B : ℕ} {E γ L J a : ℝ}
    (hc : Consistent U s (-(j:ℤ)))
    (he : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = mean v T)
    (hh : Homogeneous v)
    (hV : Potential.Posterior.Envelope v k 144 (exp (1/2*j)) (V x y))
    (hm : Measured K g mark v U s j k x p H)
    (hQ : Condition.Rule (TreeJet.table hb S x) K B j k (exp (E*j)^2))
    (hB : Layout.budget m 1 ≤ B) (hS : S ⊆ box (Probe.size B j))
    (hE : Precision H 1 1 k (D+2) j E)
    (hσ : 0 < σ) (hW : 0 ≤ W)
    (hd : ∀ i : Index p, (p.get i).2.1 * exp (-σ*W) ≤ ‖c-(p.get i).1‖)
    (hz : ∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖)
local notation "X₀" => exp (ε*j)
local notation "L₀" => Profile.test U s (-(j:ℤ))
local notation "g₁" => max g 16

theorem allotment (J L W σ δ : ℝ) (j : ℕ) :
    exp (J*L*W)*exp (δ/20*j) * (exp (σ*W)*exp (δ/20*j)^9) =
      exp ((J*L+σ)*W) * exp (δ/2*j) := by
  rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  push_cast
  ring

include hc he hh hV hm hQ hB hS hE hσ hW hd hz

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 4096 in
theorem here (hj : 4 ≤ j) (hn : 1 ≤ n) (hδ : 0 < δ)
    (hk : 2*(k+1:ℝ) ≤ exp (δ/20*j))
    (hJ : 1 ≤ J) (hl : (p.length:ℝ) ≤ L*W)
    (hp : (T₀).Positive (mean v (T₀).sites))
    (hcost : Density.Unchanged.Covered T₀ L₀ (mean v (T₀).sites) x k (2*n) J (exp (δ/20*j)))
    (hu : Whitney.Mark.Normal K g j mark p U s x k (Arm.test (δ/20) k j) γ)
    (hbox : box (Survey.extentBox m j) ⊆ S)
    (hr : ∀ i : Index p, Expense.Record K g₁ j [reduced σ W (p.get i)])
    (hf : ∀ i : Index p, Inner.Cost K g₁ j k (2*n) U s mark (reduced σ W (p.get i)) x
      (Inner.height K g j mark p v i σ W) (exp (δ/20*j))) :
    Raw hb h mark hv V x y σ W (exp ((J*L+σ)*W)*exp (δ/2*j)) r k n D := by
  have hv' := Condition.center_of_envelope hE.one hQ.budget
    (Density.Replacement.positive hb he) hh (TreeJet.Adjust.probability hb x he S)
    hv hV hE.envelope
  have ha := subwords hb x he h hJ hl hp hcost
  have h₀ : 0 ≤ exp (J*L*W)*exp (δ/20*j) := by positivity
  rw [← allotment]
  by_cases ht : ∀ i : Index p, distant g c (p.get i)
  · refine all_far h mark x hz hb hc he hv V y hm hQ hB hS hE hv' h₀ ha ht
      (le_mul_of_one_le_right h₀ ?_)
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_exp_iff.mpr (mul_nonneg hσ.le hW))
      (one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity)))
  obtain ⟨i,hi⟩ := not_forall.mp ht
  exact one_near h mark x hσ hW (hr i) ((hr i).parcel.inside.trans hbox) (hd i) hi hz
    hb hc he hv V y hm hQ hB hS hE hv' h₀ ha hj hn (by positivity) hk hu (hf i) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
