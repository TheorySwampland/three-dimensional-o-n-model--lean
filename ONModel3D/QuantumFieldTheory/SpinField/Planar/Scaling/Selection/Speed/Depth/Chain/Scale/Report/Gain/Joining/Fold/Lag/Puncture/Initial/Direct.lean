module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Truncate.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Wedge.Detect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the insertion is within polynomial distance of the mark, reveal their joint support once. The ordinary law, the centered value, and both output colors are those of this single prediction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical hiding halfTurn
open Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root
open Block (width center)
open Recovery.Letter (Sensor)
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
open Relay.Layout (Placed domain)
open Expense (Price Colored Commutes action)
open TreeJet.Elevation (height)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : State} {m L N j d a k B : ℕ} {K : Channel (width m) A}
    {p : Site} {ε γ η M Z : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {w : Price ν m ε} {hc : Meet.Mixing.Interior K}

open Meet.Reading (project)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Expense (Same)
open Relay.Truncate (signal)

variable {V : Finset Site} {D H : ℝ} {t : ℕ} {v : Site}

theorem inserted_card (h : Placed m N j d p) (ht : t ≤ j) :
    (insert p (StatisticalMechanics.move v (box (t^2)))).card ≤ j*Entry.cost N j := by
  have hj : 3 ≤ j := by have := h.large; have := Block.width_pos m; omega
  have hN := h.exponent
  have hu : 2*t^2+1 ≤ j^3 := by
    have hl := Nat.mul_le_mul_right (j^2) hj
    have hp : 1 ≤ j^2 := one_le_pow₀ h.positive
    have hv := Nat.pow_le_pow_left ht 2
    rw [pow_succ' j 2]
    omega
  have hc : (StatisticalMechanics.move v (box (t^2))).card ≤ Entry.cost N j := by
    rw [StatisticalMechanics.move,card_map,StatisticalMechanics.PhaseDiagram.Pressure.box_card]
    refine (Nat.pow_le_pow_left hu 3).trans ?_
    rw [← pow_mul,Entry.cost]
    exact Nat.pow_le_pow_right h.positive (by omega)
  have hh : 1 ≤ Entry.cost N j := one_le_pow₀ h.positive
  exact (card_insert_le ..).trans ((Nat.add_le_add hc hh).trans
    ((two_mul _).symm.le.trans (Nat.mul_le_mul_right _ (by omega))))

theorem inserted_inside (h : Placed m N j d p)
    (he : ‖v‖ + (t:ℝ)^2 ≤ (d:ℝ)/8) :
    insert p (StatisticalMechanics.move (p+v) (box (t^2))) ⊆
      TreeJet.Layout.inner m (j^N) d p := by
  refine insert_subset (h.room.within (by rw [sub_self,norm_zero]; positivity)) ?_
  intro y hy
  have ht := (Block.mem_move_box _ _ _).mp hy
  rw [Nat.cast_pow] at ht
  refine h.room.within ((norm_sub_le_norm_sub_add_norm_sub y (p+v) p).trans ?_)
  rw [add_sub_cancel_left,add_comm]
  exact (add_le_add le_rfl ht).trans he

variable [Nonempty A] (s : Stage w hc β N j k L B γ η Q)

omit [Nonempty A] in
include s in
theorem Stage.stable_read (h : Placed m N j d p) (hv : V ⊆ domain m j)
    (hV : V.card ≤ j*Entry.cost N j)
    (hs : StableLaw K B j k γ (Wedge.tolerance k) η Q) :
    Q.Faithful (Relay.Layout.read A hv) k γ (Wedge.tolerance k) η := by
  have ht := (Nat.le_add_right _ (j*Entry.cost N j)).trans (Entry.paired s.budget h.large)
  refine hs (n := 0) (Nat.zero_le _) ?_
  exact ⟨V,hv,hV.trans ht,(Kernel.reveal (id : (↥V → A) → _)).prob,
    (Kernel.reveal (id : (↥V → A) → _)).privateLaw,rfl⟩

theorem low_tolerance (k : ℕ) : Wedge.tolerance k ≤ 1 := by
  unfold Wedge.tolerance
  rw [inv_le_one₀ (by positivity)]
  linarith only [Nat.cast_nonneg (α := ℝ) k]

include s in
set_option maxHeartbeats 1800000 in
theorem Stage.direct (h : Placed m N j d p) (hp : p ∈ domain m j)
    (hs : StableLaw K B j k γ (Wedge.tolerance k) η Q) (he : η ≤ 1)
    (hv : V ⊆ TreeJet.Layout.inner m (j^N) d p)
    (hV : V.card ≤ j*Entry.cost N j) (ht : p ∈ V)
    {f : Fin 2 → A → Direction} (hf : Colored (fun g => β g) k f)
    (hD : 0 ≤ D) (hb : ∀ i x, testNorm k γ (f i x) ≤ D)
    {u : (↥V → A) → Direction}
    (hu : ∀ a : Group3, a.1 = 1 → ∀ x, Same k (u (action β V a x)) (u x))
    (hH : 0 ≤ H) (hc' : ∀ x, testNorm k γ (u x) ≤ H) :
    ∃ g : Fin 2 → Expense.Report A m (j^N) d p → Direction,
      Colored (action β (TreeJet.Layout.report m (j^N) d p).2) k g ∧
      ∀ i, Prediction Q k γ ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc)
        ((fun x => f i (x ⟨p,hp⟩)) * Relay.center Q (u ∘ project (h.fits hv)))
        (g i) (3*(D*(6*H))) (η*(3*(D*(6*H)))) := by
  let R := Relay.Layout.read A (h.fits hv)
  let φ := Relay.Truncate.signal Q (project (h.fits hv)) u
  let F (i : Fin 2) (x : ↥V → A) := f i (x ⟨p,ht⟩)*φ x
  have hw := s.stable_read h (h.fits hv) hV hs
  have hr := h.reveal hc hv s.budget s.transfer hV
  have hφ : ∀ x, testNorm k γ (φ x) ≤ 6*H :=
    Relay.Truncate.bounded hw (Wedge.tolerance_pos _).le (low_tolerance _) he u hH hc'
  have hF (i x) : testNorm k γ (F i x) ≤ D*(6*H) :=
    (map_mul_le_mul ..).trans (mul_le_mul (hb i _) (hφ x) (apply_nonneg ..) hD)
  have hfixed (a : Group3) (ha : a.1 = 1) (x : ↥V → A) :
      Same k (φ (action β V a x)) (φ x) := by
    intro n hn
    simp only [φ,Relay.Truncate.signal,map_sub]
    exact congrArg (· - _) ((hu a ha x).mul
      (show Same k (Q.law 1) (Q.law 1) from fun _ _ => rfl) n hn)
  have hcol : Colored (action β V) k F := by
    intro a ha i x
    unfold F
    rw [← mul_assoc]
    exact (hf a ha i (x ⟨p,ht⟩)).mul (hfixed a ha x)
  refine ⟨fun i => Q.predict (h.sample hc) R k γ w.δ (F i),
    hcol.step s.symmetric (fun _ ha => Expense.sample_action s.respects ha _)
      (fun g _ => read_action _ (β g)) _ _,fun i => ?_⟩
  have hi : 0 ≤ D*(6*H) := by positivity
  have hg : TreeJet.report R (F i) =
      (fun x => f i (x ⟨p,hp⟩)) * Relay.center Q (u ∘ project (h.fits hv)) := by
    exact Kernel.report_reveal (project (h.fits hv)) (F i)
  refine ⟨?_,fun y => Q.predict_bound _ _ w.tolerance.le w.small _ (hF i) y (hr.positive y)⟩
  rw [← hg]
  exact (hr.paired w.tolerance.le w.small s.tolerance (F i) hi (hF i)).mono
    (Set.Subset.refl _) le_rfl (mul_le_mul_of_nonneg_left (by linarith only [hi]) s.tolerance)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
