module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Forward.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Horizon.Supply
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the physical moving center, one forward block test agrees to every requested order with the next row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical
open UniqueCFT.Report (Law)
open Chain.Scale.Report.Gain.Carrier.Balance (attach)
open Filter MeasureTheory NonGaussian Reference
open Meet.Taylor (table)
open Recovery.Layer.Band.Tree (combine le_combine extract)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Potential
open Meet.Green (discount)
open Meet.Reading (positive)
open Jet (Fields Laws Solvers layers point)
open Selection.Speed.Depth.Radial.Magnetic.Word.Arm (Sampling)
open Update.Ring (Step)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Real (exp)
open Posterior (Envelope crop)
open Coordinate.Center (Ticket Native)
open Shift.Scale (Bounded Rapid panel radius)
open Meet (window PositiveScale)
open scoped Topology

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m n k : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {g l : Filter ℕ} {R S j : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ} {a : ℕ → ℝ}
open Asymptotics

variable (b : Jet.Series g R β hc hκ hq hh D hN hs u w r₀ Y F)
    (hν : IsFreeBoundaryState betaChi ν) (hp : Update.Ring.Physical ν η)
    (ht : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) η)
    (ht' : ∀ᶠ s in g, ∀ i < 2*R s, Step ν hc (q s i) (q s (i+1)) (display hν).choose)
    (hnative : ∀ k, Native g hκ hq (fun s => R s+1) Y F k)
    (hj : Tendsto j l g) (ha : PositiveScale l a)
    (hr : window a =o[l] fun s => (R (j s):ℝ))
    (hS : ∀ U : ℕ, ∀ᶠ s in l, ⌈exp (U*window a s)⌉₊ ≤ S (j s))

def Direct (l : Filter ℕ) (a : ℕ → ℝ) (j : ℕ → ℕ) (hκ : 0 < κ)
    (hq : ∀ s i, Lower (q s i) κ) (hc : Meet.Mixing.Interior K)
    (R : ℕ → ℕ) (F : Laws A X S) (k B p : ℕ) :=
  ∀ᶠ s in l, ∀ x : X, ‖x‖ ≤ 1 → ∀ n ≤ radius a B s, ∃ hn : combine n m ≤ S (j s),
    ∀ f : Reverse.Test A n, (∀ u, |f u| ≤ 1) →
      |coeff k (panel_read hκ hq F (j s) x (R (j s)) hn (pushed hc f)) -
        coeff k (panel_read hκ hq F (j s) x (R (j s)+1) ((le_combine n m).trans hn)
          (fun z => C (f z)))| ≤ a s^p

theorem visible (A : Type) (M : ℕ) :
    Marginal.Correction.Reveals (Shift.outer M : Word A M → _) := by
  intro x y h i hi
  exact congrFun h ⟨i.val,mem_sdiff.mpr ⟨i.property,hi⟩⟩

theorem central_discount (n : ℕ) : discount 1 ((n:ℤ)-n) = 1 := by
  simp only [sub_self,discount,Int.natAbs_zero,Nat.cast_zero,mul_zero,Real.exp_zero]

set_option maxHeartbeats 2800000 in
include b hν hp ht ht' hnative hj ha hr hS in
theorem direct (k B p : ℕ) : Direct l a j hκ hq hc R F k B p := by
  obtain ⟨r,d,hrr,hcost⟩ := common_cost b k
  obtain ⟨E,hE,hcost⟩ := hcost 1 one_pos
  obtain ⟨t,P,e,L,htt,hP,Z,hZ,δ,hδ,hT⟩ := hnative k
  obtain ⟨α₀,P₀,h₀,α,hα,ha₀⟩ := reverse_bound b hp ht k
  obtain ⟨A₀,hA₀,ha₀⟩ := ha₀ 1 one_pos
  obtain ⟨β₀,hβ,u₀,hb₀⟩ := Marginal.Series.result b hν hp ht ht' k r (by omega)
  obtain ⟨B₀,hB₀,hb₀⟩ := hb₀ 1 one_pos
  obtain ⟨γ₀,v,P₁,h₁,γ,hγ,hc₀⟩ :=
    Posterior.series b hp ht k (max t (2*(2*r))) (by omega)
  obtain ⟨C₀,hC₀,hc₀⟩ := hc₀ 1 one_pos
  obtain ⟨M,hM,hroom⟩ := room ha B m (max P₀ P₁)
  have haz := rapid_amount ha hr hM hA₀ hB₀ hC₀ hZ hE hα hβ hγ hδ P k d u₀ v e
  filter_upwards [hj.eventually ht,hj.eventually hcost,hj.eventually hT,
    hj.eventually ha₀,hj.eventually hb₀,hj.eventually hc₀,hroom,
    space ha hS M P,enough ha hr hM (L+1:ℕ),enough ha hr hM B₀,
    haz p (Nat.cast_nonneg _),ha.pos] with s hs₀ hs₁ hs₂ hs₃ hs₄ hs₅ hh₀ hh₁ hh₂ hh₃ hh₄ hh₅ x hx n hn
  let N₀ := panel a M s
  let i := R (j s)
  have ht₀ : L+1 ≤ span R j a M s := Nat.cast_le.mp hh₂
  have ht₁ : span R j a M s ≤ i := min_le_left ..
  have ht₂ : span R j a M s ≤ N₀ := (min_le_right ..).trans (Nat.div_le_self _ _)
  have hi : i < 2*R (j s) := by change i < 2*i; omega
  have hN₀ : N₀ ≤ S (j s) := (Horizon.panel_le hP ..).trans hh₁
  have hN₁ := (Nat.div_le_self N₀ 2).trans hN₀
  obtain ⟨hn₀,hn₁,hn₂⟩ := hh₀ n hn
  refine ⟨hn₀.trans hN₁,fun f hf => ?_⟩
  have hB := hs₄ x hx i hi (by change i ≤ 2*i; omega)
    (hh₃.trans (Nat.cast_le.mpr ht₂)) (visible A N₀)
  have hA := hs₃ x hx i hi hn₀ hN₁
    ((Nat.mul_le_mul_right _ (le_max_left ..)).trans hn₂) one_pos
    (pushed_unit hc (positive (hq (j s) i) hκ) (by omega) hf)
  have hC := hs₅ x hx i hi hn₀ zero_le_one
    (pushed_unit hc (positive (hq (j s) i) hκ) (by omega) hf)
  have hC' := (hs₅ x hx i hi (hn₀.trans (Nat.div_le_self N₀ 2)) zero_le_one
    (pushed_unit hc (positive (hq (j s) i) hκ) (by omega) hf)).2 hn₀ (Nat.div_le_self N₀ 2)
    ((Nat.mul_le_mul_right _ (le_max_right ..)).trans hn₂)
  have hE' := hs₁ x hx i hi
  have hZ' := hs₂ x hx N₀ (Horizon.outer a M P s) (span R j a M s) hN₀
    (by omega) (by change _ ≤ i+1; omega) ht₂ le_rfl hh₁
  have hd : discount 1 ((i:ℤ)-R (j s)) = 1 := central_discount i
  simp only [hd,mul_one] at hA hB hC hC' hE'
  have hU : polynomial C₀ (combine n m) v ≤ polynomial C₀ N₀ v :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (add_le_add le_rfl (Nat.cast_le.mpr (hn₀.trans (Nat.div_le_self _ _)))) _) hC₀.le
  have hU₀ : 0 ≤ polynomial C₀ N₀ v := by unfold polynomial; positivity
  have hx₀ := station (hc := hc) (hq := hq) (hκ := hκ) (Y := Y) (F := F)
    (s := j s) (i := i) (x := x) (k := k) (r := r) (t := t)
    (hs₀ i hi).push (by omega) (by omega) hE hE' hB hN₀ hZ' hn₀ hn₁ hf
    hU₀ (hC.1.mono le_rfl (le_max_left ..) hU) (hC'.mono le_rfl (le_max_right ..) le_rfl) hA
  exact hx₀.trans (hh₄.2.trans (Lattice.accuracy hh₅ p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Advance.Forward
end
