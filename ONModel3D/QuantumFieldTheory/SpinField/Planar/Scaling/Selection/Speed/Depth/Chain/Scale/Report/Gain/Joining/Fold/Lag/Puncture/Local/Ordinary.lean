module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Local.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Condition.Plain
import Mathlib.Tactic.Positivity

/-! Remove all gates of a fixed-length word using a single exponential budget. The resulting product can be evaluated on any set containing its original sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture

open Critical Finset PowerSeries WordJet TreeJet Reference
open Fold.Density.Still (gate)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (Index shell district thickness)
open Condition (predicted others)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m j k s g B n : ℕ} {K : Channel (width m) A}
    {p : List Signal.Mark} {S : Finset Site} {H R : ℝ}
    {U : ℤ → Reference.Expansion ℕ A X}
local notation "H₀" => thickness 4 j
local notation "Y₀" => shell m g H₀
variable (h : Survey.sites K (shell m g (thickness 4 j)) p ⊆ S) (mark : Fin 2 → A → ℝ) (x : X)
local notation "M₀" => signal h mark U s j x
local notation "G₀" => Density.Still.gate h

omit [Nonempty A] in
theorem undisturbed (Q : Model (↥S → A)) (hr : Expense.Record K g j p) (i : Index p) (L : Strip H₀)
    (E : Finset (Index p)) (hi : i ∉ E) :
    let W := (district m g H₀ (p.get i) L.outer : Set Site)ᶜ
    Local W (∏ b ∈ E, M₀ b) ∧ Local W (∏ b ∈ E, predicted Q G₀ M₀ b) := by
  intro W
  have hd (b : Index p) (hb : b ∈ E) : b ≠ i := fun he => hi (he ▸ hb)
  constructor
  · intro y z hy
    rw [Finset.prod_apply,Finset.prod_apply]
    refine prod_congr rfl fun b hb => site_local U h mark x s b W ?_ y z hy
    have hv : (g:ℝ) * ‖(p.get b).1 - (p.get b).1‖ ≤ 2*(p.get b).2.1 := by
      rw [sub_self,norm_zero,mul_zero]
      positivity
    exact fun hh => Survey.distance_outside hr.base hr.positive hr.parcel.gaps.2.1
      (fun t => (hr.parcel.gaps.2.2.2 t).1) hr.parcel.gaps.2.2.1 (hd b hb) hv
      (Survey.district_mono m g H₀ (p.get i) L.right hh)
  intro y z hy
  rw [Finset.prod_apply,Finset.prod_apply]
  exact prod_congr rfl fun b hb => projected_local Q h M₀ hr i b (hd b hb) L y z hy

variable [MeasurableSpace A] [MeasurableSingletonClass A] {v : Letters A}
    (hb : Baseline U s (-(j:ℤ))) (hc : Consistent U s (-(j:ℤ)))
    (he : ∀ E, Profile.base ∘ Profile.test U s (-(j:ℤ)) (S := E) = Meet.Mixing.mean v E)
    (hp : Measured K g mark v U s j k x p H)
local notation "Q₀" => TreeJet.table hb S x

include h hc he hp in
set_option maxHeartbeats 2100000 in
theorem plain_read (hq : Condition.Rule Q₀ K B j k R) (hB : TreeJet.Layout.budget m 1 ≤ B)
    (hs : S ⊆ box (Probe.size B j)) (hH : 0 ≤ H)
    (hR : exp (H*j) ≤ R) (hn : exp (H*j)^n ≤ R) (hl : p.length ≤ n)
    (W : Finset Site) (hw : ∀ i : Index p, (p.get i).1 ∈ W) :
    testNorm k 1 ((Survey.panel K Y₀ mark p).series (Profile.test U s (-(j:ℤ))) x -
      read U s j x (source mark U s j x p hw)) ≤ p.length * R⁻¹ := by
  have ha := hp.1
  let L := Strip.inset H₀
  let hi : ∀ i : Index p, (p.get i).1 ∈ S :=
    fun i => h (Survey.included K Y₀ p i (by simp [Survey.support]))
  have hv : source mark U s j x p hi = ∏ b, M₀ b := by
    funext a
    rw [Finset.prod_apply]
    rfl
  rw [projected_series hb hc h mark x,source_read mark hc x p hw hi,hv]
  have ht := Condition.plain_all M₀
    (fun i => ↑(district m g H₀ (p.get i) L.inner))
    (fun i => (district m g H₀ (p.get i) L.outer : Set Site)ᶜ)
    (fun i => Condition.assigned hq hB hs ha h i L)
    (fun i => signal_local U h mark x s i L)
    (fun i => undisturbed (U := U) (s := s) h mark x Q₀ ha i L)
    (fun E => ⟨hp.originals hb mark x h hH hn hl E,hp.projected hb hc mark x h he hR E⟩)
  rw [show Fintype.card (Index p) = p.length by simp [Index]] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture
end
