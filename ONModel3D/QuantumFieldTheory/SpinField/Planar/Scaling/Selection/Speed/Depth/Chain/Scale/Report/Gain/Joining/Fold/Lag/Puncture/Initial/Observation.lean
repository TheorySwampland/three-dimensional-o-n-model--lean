module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the clipped original signal on the inner report. The scalar arm is restricted to the requested radius and averaged over internal colors before the joint prediction. -/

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

open Recovery.Letter (Word)
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open Expense (Same)

variable {t : ℕ} {v : Site} {θ H μ W : ℝ} {π₀ : Sensor A 0 L} {mark : Fin 2 → A → ℝ}

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem colored_point (hm : Expense.Marked β mark) (b : Direction) (k : ℕ) :
    Colored (fun g => β g) k (Exchange.Lift.read mark b) := by
  intro g hg i y
  unfold Exchange.Lift.read
  rw [← mul_assoc]
  exact (hm.source k g hg i y).mul (fun _ _ => rfl)

set_option maxHeartbeats 1600000 in
theorem Stage.scalar (s : Stage w hc β N j k L B (Arm.test θ k t) (exp (-μ*t)) Q)
    (h : Placed m N j d p) (hp : Covariant β (reader π₀)) (hθ : 0 < θ) (hH : 0 ≤ H)
    {X : (↥(domain m j) → A) → Direction}
    (hx : ∀ g : Group3, g.1 = 1 → ∀ x, Same k (X (action β (domain m j) g x)) (X x))
    (hr : Relay.Trace.Reading hc Q π₀ N k d p (exp (H*t)) (exp (-(μ+θ)*t)) W X) :
    ∃ g : Expense.Report A m (j^N) d p → Direction,
      (∀ a : Group3, a.1 = 1 → ∀ y, Same k
        (g (action β (TreeJet.Layout.report m (j^N) d p).2 a y)) (g y)) ∧
      Prediction Q k (Arm.test θ k t) ↑(TreeJet.Layout.outer m (j^N) d p)
        (h.sample hc) X g (exp (H*t)) (exp (-μ*t)*exp (H*t)) ∧
      ((h.sample hc).reference π₀ (center 0 L p) (width L*d) (width L*d)).mass
        k (Arm.test θ k t) g ≤ W*((d:ℝ)^3)⁻¹ := by
  obtain ⟨_,u,hu,hm⟩ := hr
  obtain ⟨g,hg,hi,hb⟩ := scalar_prediction hp (h.housed hc π₀ (r := width L*d) (by omega))
    (fun _ ha => Expense.sample_action s.respects ha _) s.symmetric hx hu
  refine ⟨g,hi,(small_prediction hθ t hg).mono (Set.Subset.refl _) le_rfl ?_,
    (small_mass hθ t _ k g).trans (hb.trans hm)⟩
  rw [← exp_add,show -(μ+θ)*t+θ*t = -μ*t by ring]
  exact le_mul_of_one_le_right (exp_pos _).le (one_le_exp (by positivity))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem project_crop {S T U : Finset Site} {z : Site}
    (hs : StatisticalMechanics.move z S ⊆ T) (ht : T ⊆ U)
    (hu : StatisticalMechanics.move z S ⊆ U) (f : (↥S → A) → Direction) :
    (f ∘ crop hs) ∘ Meet.Reading.project ht = f ∘ crop hu := rfl

variable [Nonempty A]

set_option maxHeartbeats 2800000 in
theorem Stage.elementary (s : Stage w hc β N j k L B (Arm.test θ k t) η Q)
    (h : Placed m N j d p) (hp : p ∈ domain m j)
    (hs : StableLaw K B j k (Arm.test θ k t) (Wedge.tolerance k) η Q)
    (he : η ≤ 1) (ht : t ≤ j) (hθ : 0 < θ) (hH : 0 ≤ H)
    (hv : StatisticalMechanics.move (p+v) (box (t^2)) ⊆ domain m j)
    (ha : ‖v‖ + (t:ℝ)^2 ≤ (d:ℝ)/8)
    (hf : Expense.Marked β mark) (hZ : 0 ≤ Z) (hm : ∀ i z, |mark i z| ≤ Z)
    (b : Direction) {V : Word A (t^2) → Direction} (hV : Axial.Fixed β k V) :
    let D := 3*(Z*testNorm k (Arm.test θ k t) b*(6*H))
    ∃ f : Fin 2 → Expense.Report A m (j^N) d p → Direction,
      Colored (action β (TreeJet.Layout.report m (j^N) d p).2) k f ∧
      ∀ i, Prediction Q k (Arm.test θ k t) ↑(TreeJet.Layout.outer m (j^N) d p) (h.sample hc)
        ((fun x => Exchange.Lift.read mark b i (x ⟨p,hp⟩)) *
          Relay.center Q ((Relay.Truncate.cut k H ∘ V) ∘ crop hv))
        (f i) D (η*D) := by
  let S := StatisticalMechanics.move (p+v) (box (t^2))
  let Y := insert p S
  have hd : S ⊆ Y := subset_insert _ _
  let u := (Relay.Truncate.cut k H ∘ V) ∘ crop hd
  have hi (a : Group3) (ha : a.1 = 1) (x : ↥Y → A) :
      Same k (u (action β Y a x)) (u x) :=
    clipped hV H a ha (crop hd x)
  have hb (x : ↥Y → A) : testNorm k (Arm.test θ k t) (u x) ≤ H :=
    (small_norm hθ k t _).trans (Relay.Truncate.cap hH _)
  have hv' : Y ⊆ TreeJet.Layout.inner m (j^N) d p := inserted_inside h ha
  have hY : Y.card ≤ j*Entry.cost N j := inserted_card (v := p+v) h ht
  have hz : 0 ≤ Z * testNorm k (Arm.test θ k t) b := mul_nonneg hZ (apply_nonneg ..)
  have hf' := Exchange.Lift.price (k := k) (r := Arm.test θ k t) (z := b) hm le_rfl hZ
  have hh := s.direct (V := Y) (D := Z * testNorm k (Arm.test θ k t) b)
    (u := u) h hp hs he hv' hY (mem_insert_self ..) (colored_point hf b k) hz hf' hi hH hb
  have hw : u ∘ Meet.Reading.project (h.fits hv') = (Relay.Truncate.cut k H ∘ V) ∘ crop hv :=
    project_crop hd (h.fits hv') hv _
  rw [hw] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
