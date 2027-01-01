module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Compose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Integrability.Horizontal

/-! A simultaneous estimate for every cheap observation at the
selected layer, including the edge of the visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Finset Reference Meet Meet.Reading Meet.Trajectory Meet.Green
open Translate (place)
open Offset (gain gain_later gain_mono sections length sections_top sections_move sections_iff)
open Window (evaluate)
open Word.Arm (Sampling)
open Chain.Scale.Report.Gain.Carrier.Balance (move_inside)
open scoped Classical

local notation "τ" => StatisticalMechanics.move

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l g : Filter ℕ} {w J a : ℕ → ℝ}
    {S L : ℕ → ℕ} {Z : ℕ → Letters A}
    {G : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {b B D k n N M s : ℕ} {δ : ℝ} {v : Site}
    {F : ℕ → Row (Test.tests A) X}

open Window
open Meet.Posterior (Base)
open Meet.Resolvent (Sequence)
open Chain.Scale.Report (layers)
open Asymptotics

variable {m K : ℕ} {H : Channel K A} {u : Letters A} {κ : ℝ} {D₀ : Detector A X}
    {p : ℕ → ℤ → Letters A} {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    (h : Linked l w m H u κ D₀ p (layers Z))

variable [FiniteDimensional ℝ X] {ι : Type} [Fintype ι] {b₀ : Module.Basis ι ℝ X}
    {e : Letter.Pattern A → MvPowerSeries ι ℝ}
local notation "Q" => Test.samples h.lower h.source.floor
local notation "t" => Row.base Q (Row.rows w J (measured_rows G)) (D₀.pull H)


omit [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ X] in
theorem cheap_zero (n : ℕ) (δ : ℝ) (M : ℕ) (F : Row (Test.tests A) X) :
    cheap n (gain δ M) F 0 := by
  intro k _
  have hz : (0 : Test.Dual A →L[ℝ] ℝ).compContinuousMultilinearMap (F.terms k) = 0 :=
    ContinuousMultilinearMap.ext fun _ => rfl
  rw [hz,norm_zero]
  exact (Offset.gain_pos ..).le

set_option maxHeartbeats 1300000 in
theorem response (ha : PositiveScale l a)
    (hr : Compare.Response l (Weight.actual w J) t (Test.tests A).mass
      ((Test.tests A).cylinders.operator D₀) R)
    (hx : Label.Exact l (Weight.actual w J) t R) (n B M : ℕ) :
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window a s → i.natAbs ≤ Weight.actual w J s →
      (i+1).natAbs ≤ Weight.actual w J s → ∀ d : Test.Dual A →L[ℝ] ℝ,
        cheap n (gain (precision M) (length a s)) (measured_rows G (Row.index w J s i)) d →
        ‖d.compContinuousMultilinearMap (Kernel.functional (layer (R s)) i n)‖ ≤ a s^M := by
  let good (s : ℕ) (i : ℤ) (d : Test.Dual A →L[ℝ] ℝ) :=
    (i.natAbs:ℝ) ≤ B*window a s ∧ cheap n (gain (precision M) (length a s))
      (measured_rows G (Row.index w J s i)) d
  let P (s : ℕ) (i : ℤ) (d : Test.Dual A →L[ℝ] ℝ) :=
    i.natAbs ≤ Weight.actual w J s → (i+1).natAbs ≤ Weight.actual w J s →
      ‖d.compContinuousMultilinearMap (Kernel.functional (layer (R s)) i n)‖ ≤ a s^M
  have sel (s : ℕ) : ∃ i d, (1 ≤ window a s → good s i d) ∧
      (P s i d → ∀ j u, good s j u → P s j u) := by
    by_cases he : ∃ i d, good s i d ∧ ¬ P s i d
    · obtain ⟨i,d,hi,hp⟩ := he
      exact ⟨i,d,fun _ => hi,fun h => (hp h).elim⟩
    exact ⟨0,0,fun h => ⟨by simpa using mul_nonneg (Nat.cast_nonneg B) (zero_le_one.trans h),
        cheap_zero n _ _ _⟩,fun _ j d hj => Classical.byContradiction fun hh => he ⟨j,d,hj,hh⟩⟩
  choose i d hd using sel
  have hu := ha.large.mono fun s h => (hd s).1 h
  let j : Position l a := ⟨i,B,Nat.cast_nonneg _,hu.mono fun _ h => h.1⟩
  have he := compose (F := fun s => measured_rows G (Row.index w J s (i s)))
    (d := d) ha (mild hr.growth ha j) (hu.mono fun _ h => h.2)
  filter_upwards [he,Integrability.edge hx hr j] with s hs he i' hi hj hk f hf
  refine (hd s).2 (fun hi hj => ?_) i' f ⟨hi,hf⟩ hj hk
  rw [he hi hj,Row.rows]
  exact hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
