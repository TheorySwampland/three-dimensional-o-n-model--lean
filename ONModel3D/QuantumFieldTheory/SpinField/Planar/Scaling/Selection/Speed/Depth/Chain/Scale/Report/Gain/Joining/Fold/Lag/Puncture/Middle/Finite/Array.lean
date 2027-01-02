module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Middle.Finite.Switch
import Mathlib.Tactic.Positivity

/-! A fixed moment budget on actual gate marginals and the full-letter table covers every mixed subproduct in a finite change of legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite

open Critical Filter Finset Reference TreeJet WordJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Survey (shell thickness district Index stop extentBox)
open Real (exp)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g j J B k : ℕ}
    {K : Channel (width m) A} {p : List Signal.Mark} {S : Finset Site}
    {i b : Index p}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
local notation "w₀" => p.get i
variable (hj₀ : j ≤ J) (hJ : J ≤ 2*j) (hr : Expense.Record K g J p)
    (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S)

open Actual.Ancestor (BoundedJet)
open Relay.Truncate (baseline)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)
open Density.Still (gate)

def Mass {Ω : Type} [Fintype Ω] (Q : Model Ω) (k P : ℕ) (R : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (T : Kernel Ω I), Q.price T k ((k+1)*(2*(2^P*144))) ≤ R

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {s P : ℕ} {U : ℤ → Reference.Expansion ℕ A X} {mark : Fin 2 → A → ℝ}
    {c : Site} {x : X} {hb : Baseline U s (-(j:ℤ))} {R Z H : ℝ}
local notation "Q₀" => TreeJet.table hb S x
local notation "M₀" => signal h mark U s j x
local notation "F₀" => Middle.leg K g mark hb S x c

include h in
theorem mixed (hk : (k+1:ℝ) ≤ R) (hH : exp (H*j) ≤ R)
    (hu : Units U mark s j k x p H)
    (hpos : ∀ o, 0 < (Q₀).charge (gate h i) o)
    (hp : Mass Q₀ k P R)
    (f : (↥S → A) → Direction) (hfi : f = M₀ i ∨ f = F₀ (p.get i))
    (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 2^P*144) :
    BoundedJet (baseline Q₀) k n (R^4) f := by
  have h₁ : 1 ≤ R := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hk
  have hM : ∀ y, testNorm k 1 (M₀ i y) ≤ R :=
    fun _ => (hu i _).trans hH
  have hf : BoundedJet (baseline Q₀) k n (R^4) (M₀ i) :=
    Moment.uniform _ _ (by positivity) fun y => (abs_of_nonneg (apply_nonneg ..)).trans_le
      ((hM y).trans (le_self_pow₀ h₁ (by decide)))
  rcases hfi with rfl|rfl
  · exact hf
  rw [leg_at K g mark hb S x c (p.get i) (site h i) (within h i)]
  split
  · refine estimated hpos hn hk hM ?_ ?_
    · exact (Condition.price_le _ _ _ (Nat.mul_le_mul (Nat.le_succ k)
        (Nat.mul_le_mul_left 2 hn'))).trans (hp _)
    exact (Condition.price_le _ _ _ ((Nat.mul_le_mul_left 2 hn').trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)))).trans (hp _)
  exact hf

variable [Nonempty A]
include hj₀ hJ hr h

set_option maxHeartbeats 2300000 in
theorem array (hq : Condition.Rule Q₀ K B j k Z)
    (hB : 2*Layout.budget m 1 ≤ B) (hs : S ⊆ box (Probe.size B j))
    (hk : (k+1:ℝ) ≤ R) (hH : exp (H*j) ≤ R) (hZ : R^(4*P+1) ≤ Z)
    (hu : Units U mark s j k x p H) (hp : Mass Q₀ k P R)
    (A₀ : Index p → (↥S → A) → Direction)
    (hA₀ : ∀ i, A₀ i = M₀ i ∨ A₀ i = F₀ (p.get i))
    (E : Finset (Index p)) (hE : E.card ≤ P)
    (O : (↥S → A) → Direction) (ho : BoundedJet (baseline Q₀) k 144 (exp (H*j)) O)
    (hl : ∀ i ∈ E, Local (district m g H₀ (p.get i) H₀ : Set Site)ᶜ O) :
    testNorm k 1 ((Q₀).law (O * ∏ i ∈ E, M₀ i) -
      (Q₀).law (O * ∏ i ∈ E, A₀ i)) ≤ E.card*Z⁻¹ := by
  have h₁ : 1 ≤ R := (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hk
  let L := Strip.inset H₀
  have ht (b : Index p) := assigned hj₀ hJ hr h hq hB hs b L
  refine telescope Q₀ O E M₀ A₀ ?_
  intro i hi f hf' Y
  have hf (b : Index p) : f b = M₀ b ∨ f b = F₀ (p.get b) := by
    rcases hf' b with hm|ha
    · exact .inl hm
    rw [ha]
    exact hA₀ b
  have ha : Condition.Strong Q₀ k Z Y :=
    strong h₁ hZ f (E.erase i) ((card_erase_le ..).trans hE)
      (fun b _ => mixed h hk hH hu (ht b).positive hp (f b) (hf b)) (ho.mono hH)
  have hm : Condition.Strong Q₀ k Z (M₀ i) :=
    Condition.strong_uniform (zero_le_one.trans (ht i).one)
      (fun _ => ((hu i _).trans hH).trans ((le_self_pow₀ h₁ (by omega)).trans hZ))
  have hy : Local (district m g H₀ (p.get i) L.outer : Set Site)ᶜ Y := by
    refine Condition.functions_mul (fun y z he => hl i hi y z fun t ht =>
      he _ fun hmem => ht (Survey.district_mono m g H₀ (p.get i) L.right hmem))
      (local_product ?_)
    intro b hb'
    have hlocal := exterior (hb := hb) (c := c) (x := x) (mark := mark)
      hj₀ hr h (mem_erase.mp hb').1 L
    rcases hf b with he|he
    · rw [he]; exact hlocal.1
    rw [he]; exact hlocal.2
  rcases hA₀ i with h₀|h₀
  · rw [h₀,sub_self,map_zero]
    exact inv_nonneg.mpr (zero_le_one.trans (ht i).one)
  rw [h₀,leg_at K g mark hb S x c (p.get i) (site h i) (within h i)]
  split
  · rw [← neg_sub,map_neg_eq_map]
    exact (ht i).plain (signal_local U h mark x s i L) hy hm ha
  change testNorm k 1 ((Q₀).law (Y * M₀ i) - (Q₀).law (Y * M₀ i)) ≤ _
  rw [sub_self,map_zero]
  exact inv_nonneg.mpr (zero_le_one.trans (ht i).one)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Middle.Finite
end
