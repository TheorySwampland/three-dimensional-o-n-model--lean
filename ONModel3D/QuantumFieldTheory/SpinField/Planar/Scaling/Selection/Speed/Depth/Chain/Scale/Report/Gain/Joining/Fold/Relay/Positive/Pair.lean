module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Unit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Estimate the pair directly from the two physical forecasts at
distance n. Their disjoint records have a single joint sparse price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Distance

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Survey (extentBox thickness axis)
open Expense (Position StateSpace pointKernel)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {A X : Type} [Fintype A] {m s j k n : ℕ}
    {K : Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {Q : Model (StateSpace A m j)} {β : Group3 →* Equiv.Perm A} {M R Z H : ℝ}
    {mark : Fin 2 → A → ℝ} (a : Distance m j n)

local notation "S" => box (extentBox m j)
local notation "d" => (n/16)
local notation "P₀" => pointKernel (U := S) A (Subtype.mk 0 a.first.point)
local notation "P₁" => pointKernel (U := S) A (Subtype.mk (axis n) a.last.point)
local notation "f" => fun z => C (mark 0 z)

theorem axis_uses :
    (P₁).Uses (TreeJet.Layout.outer m j d 0 : Set Site)ᶜ := by
  refine (Expense.point_uses A (⟨axis n,a.last.point⟩ : ↥S)).mono ?_
  refine Set.singleton_subset_iff.mpr ?_
  have hs : axis n ∈ TreeJet.Layout.outer m j d (axis n) := Position.narrow
    (a.fits.within (by rw [sub_self,norm_zero]; positivity))
  exact fun he => Set.disjoint_left.mp a.separate he hs

theorem zero_uses (hc : Meet.Mixing.Interior K) :
    (a.first.read hc).Uses (TreeJet.Layout.outer m j d (axis n) : Set Site)ᶜ :=
  (a.first.packet hc).uses.mono (fun _ hh => Set.disjoint_left.mp a.separate hh)

variable [Nonempty A]

theorem sensed (hc : Meet.Mixing.Interior K) :
    Survey.Sensed K (j^(TreeJet.Layout.budget m 1)) j
      ((a.first.read hc).join (a.last.read hc)).prob :=
  ((a.first.packet hc).bundle.join (a.last.packet hc).bundle a.separate).sensed.widen a.first.spare

omit [Nonempty A] in
set_option maxHeartbeats 1400000 in
theorem bound (hR : 8 ≤ R) (hZ : 1 ≤ Z) (hH : 0 < H)
    (hM : 1 ≤ M) (hm : ∀ i z, |mark i z| ≤ M) (he : M ≤ Z*H)
    (h : ∀ {p : Site} (u : Position m j d p),
      ∃ v : Fin 2 → Expense.Report A m j d p → Direction,
        Expense.Forecast u hc β Q k 1 (Expense.loss Z 1) (pointKernel A ⟨p,u.point⟩)
          (fun i x => C (mark i x)) v (R^4*H) 1)
    (hp : Q.price ((a.first.read hc).join (a.last.read hc)) k 1 ≤ R) :
    testNorm k 1 (C ((H^2)⁻¹)*Q.law (report P₀ f*report P₁ f)) ≤ R^10 := by
  obtain ⟨u,hu⟩ := h a.first
  obtain ⟨v,hv⟩ := h a.last
  have ht : 0 ≤ R^4*H := by positivity
  have h₁ := hu.test (a.axis_uses (A := A)) f (zero_le_one.trans hM)
    (fun z => by simpa only [testNorm,radius_C,realNorm_eq] using hm 0 z) 0
  have h₂ := hv.test (a.zero_uses hc) (u 0) ht (hu.bound 0) 0
  rw [mul_one] at h₁ h₂
  rw [mul_comm (report P₁ f),mul_comm (report _ (v 0))] at h₂
  exact Expense.pair_density hR hZ hH hM he h₁ h₂
    (Expense.pair_bound ht (hu.bound 0) (hv.bound 0) hp)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {t : ℤ}

omit [Nonempty A] in
theorem pair (hb : Baseline U s t) (hU : Consistent U s t) (x : X) (mark : Fin 2 → A → ℝ) :
    Profile.test U s t (Lag.pairTest mark n) x =
      (table hb S x).law (report P₀ (fun z => C (mark 0 z)) * report P₁ (fun z => C (mark 0 z))) := by
  have ht : Lag.pairSites n ⊆ S := by
    rw [Lag.pairSites,insert_subset_iff,singleton_subset_iff]
    exact ⟨a.first.point,a.last.point⟩
  rw [hU ht,← table_raw hb]
  unfold Model.raw
  refine congrArg (table hb S x).law (funext fun y => ?_)
  rw [Pi.mul_apply,Expense.point_report,Expense.point_report,← map_mul]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive.Distance
end
