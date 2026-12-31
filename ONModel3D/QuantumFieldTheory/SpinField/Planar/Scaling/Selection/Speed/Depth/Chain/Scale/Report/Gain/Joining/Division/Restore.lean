module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division.Distance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The window approximation extends to every unit test of the
magnetic record, with arbitrary accuracy for every sufficiently
fine common mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division

open Filter MeasureTheory Reference Reflect.Readout
open QFTInfra.Foundation
open Recovery.Strong.Magnetic (Window info info_le record)
open Carrier.Spin (joint hidden visible letter word_measurable word_bounded word_integrable)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : FieldLaw 2} {U : ℕ → Sensor (Field 2) A} {q : Letters A}
open Recovery.Relay.Label (clip clip_nonneg clip_le_one measurable_clip clip_eq)
open Recovery.Separation.Transfer (product_bound)

variable {ρ : Measure (Space A)} [IsProbabilityMeasure ρ]
    {V W B : Set (Point 2)} {L R : ℕ → Set Site} {S : ℕ → Finset Site}
    {X Y : Field 2 → ℝ} {ε : ℝ} [Nonempty A]

def Close (ρ : Measure (Space A)) (n : ℕ) (X : Field 2 → ℝ) (f : (Site → A) → ℝ)
    (ε : ℝ) : Prop :=
  (∫ p, |X p.1 - f (letters n p)| ∂ρ) ≤ ε

def Available (ρ : Measure (Space A)) (L : ℕ → Set Site) (X : Field 2 → ℝ) : Prop :=
  ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ T : Finset Site, ∃ f : (Site → A) → ℝ,
    (T : Set Site) ⊆ L n ∧ Reads T f ∧ Close ρ n X f ε

theorem restore (hρ : Coupled μ U ρ) (hr : Restores μ U)
    (hm : Moments μ) (hc : Covers L V) (hx : Measurable[info V] X)
    (hu : ∀ x, 0 ≤ X x ∧ X x ≤ 1) : Available ρ L X := by
  have hv : UnitTest X := ⟨hx.mono (info_le V) le_rfl,hu⟩
  have hX := hv.two μ.toMeasure
  intro ε he
  have hε := half_pos he
  obtain ⟨Y,hY,hxy⟩ := Recovery.Strong.Exterior.dense μ hx hX (pow_pos hε 2)
  obtain ⟨T,g,hg,hs,hl⟩ := cylinder hρ hr hm hc hY
  have hy := hY.memLp μ.toMeasure
  have hL := hX.comp_measurePreserving hρ.field
  have hR := hy.comp_measurePreserving hρ.field
  have hd : (∫ p, |X p.1 - Y p.1| ∂ρ) ≤ ε/2 := by
    refine (pull hρ.field (hX.integrable one_le_two |>.sub
      (hy.integrable one_le_two)).abs.aestronglyMeasurable).trans_le ?_
    exact (first_le hX hy).trans (Real.sqrt_le_iff.mpr ⟨hε.le,hxy.le⟩)
  filter_upwards [hs,hl.eventually_lt_const (pow_pos hε 2)] with n hn ht
  have hw : Reads (T n) (clip ∘ g n) :=
    ⟨fun _ _ h => congrArg clip (hg n h),fun _ => clip_nonneg _,fun _ => clip_le_one _⟩
  refine ⟨T n,clip ∘ g n,hn,hw,?_⟩
  have hi := (word_two (hg n) ((U n).draw μ)).comp_measurePreserving (hρ.word rfl)
  have hh := (unit_word hw).comp (measurable_letters n)
  have hd' : (∫ p, |Y p.1 - g n (letters n p)| ∂ρ) ≤ ε/2 := by
    simp_rw [abs_sub_comm (Y _)]
    exact (first_le hi hR).trans (Real.sqrt_le_iff.mpr ⟨hε.le,ht.le⟩)
  have hx' := hL.integrable one_le_two
  refine (integral_mono (hx'.sub (hh.integrable ρ)).abs
    (hx'.sub (hi.integrable one_le_two)).abs (fun p => clip_distance (hu p.1) _)).trans ?_
  exact (integral_triangle hx' (hR.integrable one_le_two)
    (hi.integrable one_le_two)).trans ((add_le_add hd hd').trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Division
end
