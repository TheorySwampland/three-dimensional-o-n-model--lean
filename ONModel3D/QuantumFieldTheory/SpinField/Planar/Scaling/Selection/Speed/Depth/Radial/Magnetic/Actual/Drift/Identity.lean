module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift.Source
import Mathlib.Tactic.Linarith

/-! Exact reverse equation for a truncation, with its entire
discarded high-degree part kept as a single polynomial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift

open Filter Finset Reference
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Reverse (Test Row normAt lift normAt_nonneg normAt_mono)
open Translate (place)
open Offset
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {b k j B H n m d N M r o : ℕ} {P Q : Letters A} {F G : Reverse.Row A N}
    {c δ ε C D T : ℝ} {v : Site}

variable {l : Filter ℕ} {L R S : ℕ → ℕ} {q : ℕ → ℕ → Letters A}
    {V W : ∀ s, ℕ → Reverse.Row A (S s)} {a : ℕ → ℝ}

open MeasureTheory NonGaussian
open Meet.Reading (positive)
open Update.Dual (Priced reading)
open Update.Ring (input input_two input_le span)
open Update (Layers posterior)
open Integrability (Strong tariff tariff_nonneg budget_le rough_le)
open Chain.Scale.Report.Gain.Carrier (Decays)
open Jet (Panel Tame following)

variable {X : Type} [NormedAddCommGroup X] {κ η : ℝ} {K : Channel (width m) A}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {hc : Meet.Mixing.Interior K}
    {hκ : 0 < κ} {hν : IsFreeBoundaryState betaChi ν} {U : Panel A X S}
    {x : ℕ → X} {Z : ℕ → ℕ → Letters A}

open Update.Power (Pair extract)
open Actual.Polynomial (nonlinear leading curve_eq pieces part tail)
open Jet (curve)
variable [Nonempty A] {t : ℕ → ℝ}

variable {p : ℕ → Letters A}

omit [Nonempty A] in
theorem head_eq (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (Y : Jet.Field p) (F : Jet.Law A N) (i n : ℕ) (t : ℝ) :
    let w := leading (Jet.point hκ hp Y F i) n t
    Polynomial.field hκ hp Y n t i = t • w.1 ∧
      Polynomial.row F n t (i+1) = t • w.2 := by
  intro w
  have he := (Polynomial.pair hκ hp Y F n t i).trans (curve_eq _ n t)
  exact ⟨congrArg Prod.fst he,congrArg Prod.snd he⟩

set_option maxHeartbeats 1200000 in
omit [Nonempty A] in
theorem identity (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hp : ∀ i, Lower (p i) κ)
    (Y : Jet.Field p) (F : Jet.Law A N) (i n : ℕ) (t : ℝ)
    (ht : K.push (p i) = p (i+1))
    (he : Polynomial.defect hc hκ (hp i) N (Polynomial.row F n t i,
      Polynomial.field hκ hp Y n t i,Polynomial.row F n t (i+1)) =
      (Polynomial.force hc hκ hp Y F n t i).2) (f : Test A N) :
    let u := Jet.point hκ hp Y F i
    let v := t • (leading u n t).1
    let hq := positive (hp i) hκ
    let hz := positive (hp (i+1)) hκ
    let T := nonlinear hc hq hz N
    Polynomial.row F n t i f =
      ((pieces T n (v,Polynomial.row F n t (i+1))).2 - t^(n+1) • (tail u T n n t).2 +
        reading hc hq 1 v (Update.average hz N)) f +
      Polynomial.row F n t (i+1) (Reverse.predict hc hκ hp N i f) := by
  intro u v hq hz T
  have h₀ := LinearMap.congr_fun he f
  change Polynomial.row F n t i f -
    Polynomial.row F n t (i+1) (Reverse.predict hc hκ hp N i f) -
    Polynomial.charge hc hκ (hp i) N (Polynomial.field hκ hp Y n t i) f =
      (Polynomial.force hc hκ hp Y F n t i).2 f at h₀
  have h₁ : (pieces T n (v,Polynomial.row F n t (i+1))).2 -
      t^(n+1) • (tail u T n n t).2 = (Polynomial.force hc hκ hp Y F n t i).2 := by
    have h₂ := congrArg Prod.snd (Polynomial.error hc hκ hp Y F i n n le_rfl t)
    change (pieces T n (curve u n t)).2 - (Polynomial.force hc hκ hp Y F n t i).2 =
      t^(n+1) • (tail u T n n t).2 at h₂
    rw [show curve u n t = (v,Polynomial.row F n t (i+1)) from
      (Polynomial.pair hκ hp Y F n t i).symm.trans
        (congrArg (fun z => (z,Polynomial.row F n t (i+1))) (head_eq hκ hp Y F i n t).1)] at h₂
    exact sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp h₂).trans (add_comm ..))
  rw [h₁,LinearMap.add_apply,Update.Dual.reading_apply,Update.response_first hc _ _ ht]
  rw [(head_eq hκ hp Y F i n t).1] at h₀
  exact sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h₀)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Drift
end
