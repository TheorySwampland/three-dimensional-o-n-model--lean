module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Widen

/-! Both updates can be evaluated in a smaller output cube before widening. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
    (s : Active m S.r) (j : Fin s.val.card → Mode A)
local notation "I" => Fin s.val.card
local notation "E" => (A → Mass F u)

def grid : Layout F u v (Report.zone m S.r).card := baseAt S H (row m S.r)

def direct (η : Wide) (K : Reference.Channel (width m) A) (Y : E) (c : A) : Mass F v :=
  ∑ a : Child m S.r → A, probability K c a •
    (grid S H).product η S.protect S.region.small (fun i => Y (a i))

def printedRow (η : Wide) (x : Table.Map F.Tone) (Y : E) (c : A) : Mass F v :=
  ∑ θ, ∑ s : Active m S.r, ∑ j, S.weights.coefficient c θ s.val j •
    (topAt S H s j).product η S.protect S.region.small
      (fun i => S.combined x Y (S.depth s j i) (j i))

theorem direct_bundle (Y : E) (c : A) :
    (grid S H).product η S.protect S.region.small (bundle S Y s j) =
      ∑ a : Child m S.r → A, Report.observable S.mark (fill c a) s.val j •
        (grid S H).product η S.protect S.region.small (fun i => Y (a i)) := by
  unfold bundle
  rw [ContinuousMultilinearMap.map_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ _ (fun i => weight s S.mark j i (a i)) (fun i => Y (a i)),
    product s S.mark j c a]

theorem direct_expansion {K : Reference.Channel (width m) A} (hk : S.weights.Realizes K S.mark S.r)
    (Y : E) (c : A) :
    direct S H η K Y c = ∑ θ, ∑ s : Active m S.r, ∑ j, S.weights.coefficient c θ s.val j •
      (grid S H).product η S.protect S.region.small (bundle S Y s j) := by
  simp only [direct,probability,hk.identity,sum_smul,mul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [direct_bundle S H s j Y c,smul_sum]

theorem direct_widen (h : v ≤ u) (K : Reference.Channel (width m) A) (Y : E) (c : A) :
    widen h S.η (direct S H S.η K Y c) = update S K Y c := by
  rw [direct,map_sum,update]
  refine sum_congr rfl fun a _ => ?_
  rw [map_smul,widen_product h S.η S.protect (grid S H) (layout S) rfl rfl S.region.small]
  rfl

theorem printed_widen (h : v ≤ u) (x : Table.Map F.Tone) (Y : E) (c : A) :
    widen h S.η (printedRow S H S.η x Y c) = S.update x Y c := by
  rw [printedRow,S.update_apply]
  simp only [map_sum,map_smul]
  refine sum_congr rfl fun θ _ => sum_congr rfl fun s _ => sum_congr rfl fun j _ => ?_
  rw [widen_product h S.η S.protect (topAt S H s j) (S.layout s j) rfl rfl S.region.small]

theorem site_center (i : I) : (grid S H).center (index s i) = (baseAt S H s).center i :=
  congrArg Report.center (index_site s i)

theorem site_scale (i : I) : (grid S H).scale (index s i) = (baseAt S H s).scale i :=
  (Initial.Step.layout_scale S (row m S.r) (index s i)).trans
    (Initial.Step.layout_scale S s i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
