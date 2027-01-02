module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Relocate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Forecast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Compare the original magnetic reading to the uncut bundle. Only one leg can require a new terminal ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle

open Critical Filter Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width mem_move_box)
open Survey (Index shell thickness district)
open Relay.Positive (Range)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j r : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {a : Signal.Mark} {σ W : ℝ} {c : Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "b₀" => (width m:ℝ)
local notation "g₁" => max g 16

open WordJet
open Density.Still (selected)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s k B : ℕ} {S : Finset Site} {R : ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    (hr : Expense.Record K g j p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)
    (mark : Fin 2 → A → ℝ) (x : X)
    (hσ : 0 < σ) (hw : 0 ≤ W)
    (ht : Expense.Record K (max g 16) j [reduced σ W (p.get i)])
    (hs : Survey.sites K (shell m (max g 16) (thickness 4 j)) [reduced σ W (p.get i)] ⊆ S)
    (hd : (p.get i).2.1 * exp (-σ*W) ≤ ‖c-(p.get i).1‖)
    (hi : ¬ distant g c (p.get i))
    (hz : ∀ i : Index p, 4*(r:ℝ) ≤ ‖c-(p.get i).1‖)
local notation "v₀" => reduced σ W (p.get i)
local notation "z₀" => (StatisticalMechanics.move c (box r) : Set Site)
local notation "Y₁" => ring m g j σ W (p.get i)
local notation "E₀" => (univ.erase i)
local notation "U₀" => Finset.Subset.trans (Entry.Single.within (Expense.Record.single ht (only v₀))) hs
local notation "R₀" => Entry.sample K Y₁ U₀
local notation "T₀" => Survey.panel K Y₀ mark p
local notation "L₀" => Profile.test U s (-(j:ℤ))
local notation "M₀" => signal h mark U s j x i

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {n D : ℕ} {H ε Z C₀ C₁ E γ : ℝ} {v : Letters A}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (he : ∀ T, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := T) = Meet.Mixing.mean v T)
    (hv : StatisticalMechanics.move c (box (j^2)) ⊆ S)
    (V : X → X → (↥(box (j^2)) → A) → Direction) (y : X)
local notation "Q₀" => TreeJet.table hb S x
local notation "Z₁" => Relay.center Q₀ (V x y ∘ crop hv)
local notation "O₀" => retained h mark U s x E₀
local notation "H₁" => Inner.height K g j mark p v i σ W
local notation "R₁" => exp (E*j)^2
local notation "X₁" => exp (ε*j)
local notation "S₀" => Density.Still.retained (K := K) (Y := Y₀) (w := p) mark L₀ x

variable (hm : Measured K g mark v U s j k x p H)
    (hQ : Condition.Rule (TreeJet.table hb S x) K B j k (exp (E*j)^2))
    (hB : Layout.budget m 1 ≤ B) (hS : S ⊆ box (Probe.size B j))
    (hE : Precision H 1 1 k (D+2) j E)
    (hv' : Condition.Strong (TreeJet.table hb S x) k (exp (E*j)^2)
      (Relay.center (TreeJet.table hb S x) (V x y ∘ crop hv)))
    (h₀ : 0 ≤ C₀) (ha : Subwords hb x h mark k (2*n) C₀)
include hm hQ hB hS hE hv' hc he hz h₀ ha

set_option maxHeartbeats 2200000 in
theorem all_far (hd' : ∀ b : Index p, distant g c (p.get b)) (hZ : C₀ ≤ Z) :
    Raw hb h mark hv V x y σ W Z r k n D := by
  have ho := outside hb hc he h mark x y hv V hm hQ hB hS hE hv' hd'
  have hh := outside_read hb K Y₀ mark p h hv V x y hc _ _ ho
  refine ⟨_,inferInstance,selected h univ,S₀ univ,⟨whole hm.1 h hz hd'⟩,
    Or.inl ⟨hd',unchanged h mark x univ⟩,?_,?_⟩
  · exact (lowered Q₀ _ _ h₀ (ha univ)).trans (pow_le_pow_left₀ h₀ hZ n)
  rw [unchanged h mark x univ]
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) j]

include ht hs hi hd hw hσ in
set_option maxHeartbeats 3400000 in
theorem one_near (hj : 4 ≤ j) (hn : 1 ≤ n) (hε : 0 < ε) (hk : 2*(k+1:ℝ) ≤ X₁)
    (hu : Whitney.Mark.Normal K g j mark p U s x k (Arm.test ε k j) γ)
    (hf : Inner.Cost K g₁ j k (2*n) U s mark v₀ x H₁ X₁)
    (hZ : C₀ * (exp (σ*W)*X₁^9) ≤ Z) :
    Raw hb h mark hv V x y σ W Z r k n D := by
  have ho := uncut hb hc he h mark x y hv V hm hQ hB hS hE hv' hj i hi
  have ha₀ : Condition.Strong Q₀ k R₁ O₀ := by
    unfold retained
    rw [projected_product hb hc h mark x E₀]
    exact hm.projected hb hc mark x h he hE.single E₀
  have h₁ := relocate hm.1 h mark x hσ hw ht hs hd hb hv (V x y) hQ hB hS
    (hm.single hb mark x h hE.single i) ha₀ hv'
  have h₂ := shifted_cost h mark x ht hs hb hc he hε hk (by omega : 1 ≤ 2*n) hu hf
  refine ⟨_,inferInstance,(selected h E₀).join R₀,fun z => S₀ E₀ z.1 *
    Condition.forecast Q₀ R₀ M₀ z.2,⟨bundle hm.1 h hσ hw ht hs hd hi hz⟩,
    Or.inr ⟨i,hi,U₀,moved h mark x ht hs hb⟩,?_,?_⟩
  · exact (joint Q₀ (selected h E₀) R₀ (S₀ E₀) _ h₀ (by positivity) (ha E₀) h₂).trans
      (pow_le_pow_left₀ (by positivity) hZ n)
  rw [moved h mark x ht hs hb]
  have he₁ := h₁.trans hE.error
  have he₂ := ho.2
  refine Density.Replacement.join (D := (D:ℝ)+1) (by omega) (he₂.trans ?_) (he₁.trans ?_) <;>
    apply Real.exp_le_exp.mpr <;> push_cast <;> linarith only [Nat.cast_nonneg (α := ℝ) j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
