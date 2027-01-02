module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Reverse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Relocate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Undo the optional change of ring after pairing with an arbitrary bounded test on the protected zone. -/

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
local notation "S₀" => Density.Still.retained mark L₀ x

local notation "w₀" => fun b : Index p => leg K g mark hb S x c (p.get b)

variable (hm : Measured K g mark v U s j k x p H)
    (hQ : Condition.Rule (TreeJet.table hb S x) K B j k (exp (E*j)^2))
    (hB : Layout.budget m 1 ≤ B) (hS : S ⊆ box (Probe.size B j))
    (hE : Precision H (2*Z) 1 k D j E)
    (Y : (↥S → A) → Direction)
    (hY : Guard k 1 ↑(StatisticalMechanics.move c (box r)) Y (exp (Z*j)))

include hm hQ hB hS hE hc he hY hσ hw hz

include ht hs hi hd in
set_option maxHeartbeats 2600000 in
theorem restored :
    testNorm k 1 ((Q₀).law (shifted hb h mark x σ W i U₀ * Y) -
      (Q₀).law ((∏ b, (w₀) b) * Y)) ≤ exp (-(D:ℝ)*j) := by
  let L := Strip.inset H₀
  have ht' := Condition.assigned hQ hB hS ht hs (only v₀) L
  have hM : Local ↑(district m g₁ H₀ v₀ L.inner) M₀ :=
    site_local U h mark x s i _ (Strip.position m g₁ H₀ v₀ L)
  have hO : Condition.Strong Q₀ k R₁ O₀ := by
    unfold retained
    rw [projected_product hb hc h mark x E₀]
    exact hm.projected hb hc mark x h he hE.single E₀
  have hY' : Local (district m g₁ H₀ v₀ L.outer : Set Site)ᶜ Y := by
    intro u v huv
    refine hY.region u v fun z hz' => huv z fun he => ?_
    exact disjoint_left.mp (zone (i := only v₀) ht (reduced_distant hd) (hz i))
      hz' (Survey.district_mono m g₁ H₀ v₀ L.right he)
  have hy : exp (Z*j) ≤ R₁ := by
    have hr := hE.envelope
    rw [show 2*Z/2 = Z by ring] at hr
    refine (le_mul_of_one_le_left (Real.exp_pos _).le
      (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k))).trans (hr.trans ?_)
    exact (div_le_self (Real.exp_pos _).le one_le_two).trans (le_self_pow₀ hE.one two_ne_zero)
  have hY'' : Condition.Strong Q₀ k R₁ Y :=
    Condition.strong_uniform (by positivity) fun z => (hY.bound z).trans hy
  have hr₀ := substitute ht' hM (retained_local hm.1 h mark x hσ hw ht L)
    hY' (hm.single hb mark x h hE.single i) hO hY''
  rw [touching hm.1 h mark x hi hb hc,mul_assoc,← neg_sub,map_neg_eq_map]
  exact hr₀.trans hE.error

set_option maxHeartbeats 2100000 in
theorem recover (hbox : box (Survey.extentBox m j) ⊆ S)
    (hsmall : ∀ b : Index p, Expense.Record K g₁ j [reduced σ W (p.get b)])
    (hlo : ∀ b : Index p, (p.get b).2.1*exp (-σ*W) ≤ ‖c-(p.get b).1‖)
    (O : (↥S → A) → Direction) (ho : Preserved hb h mark x σ W c O) :
    testNorm k 1 ((Q₀).law (O*Y) - (Q₀).law ((∏ b, (w₀) b) * Y)) ≤ exp (-(D:ℝ)*j) := by
  rcases ho with ⟨ha,rfl⟩ | ⟨t,hu,_,rfl⟩
  · rw [exterior_product hm.1 h mark x hb hc univ (fun b _ => ha b),sub_self,map_zero]
    exact (Real.exp_pos _).le
  exact restored h mark x hσ hw (hsmall t) ((hsmall t).parcel.inside.trans hbox)
    (hlo t) hu hz hb hc he hm hQ hB hS hE Y hY

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle
end
