module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Band.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Angle.Result
import Mathlib.Tactic.Positivity

/-! Recover the exact angular trial on the chart with an outer box
of eight radii and an updated core of three. The local screen is
computed in the full chart before reducing the updated core. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band.Tree (combine group)
open Angle (flat Exterior)
open Angle.Chart (conditional)
open Reflect.Trial (posterior_stays)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

open Filter
open Angle (Chart)
open Block (width)
open Real (exp)

namespace Tilt.Field

variable {X : Type} [MeasurableSpace X] {e : Experiment (Word A m) X} {ℓ : ℕ}

def restrict (b : Field e v R R L) (hu : u ≤ R) : Field e v R u L where
  ν := b.ν
  p := b.p
  P := b.P
  κ := b.κ
  δ := b.δ
  free := b.free
  reported := b.reported
  W := b.W
  G := b.G
  nonneg := b.nonneg
  bounded := b.bounded
  outer σ τ h := b.outer σ τ fun w hw => h w fun hi =>
    hw (Critical.Cut.box_subset (Nat.add_le_add_right (Nat.mul_le_mul_right (width m) hu) m) hi)
  spin := b.spin
  measurable := b.measurable
  positive := b.positive
  sample := b.sample

theorem room (m : ℕ) (hℓ : 8 ≤ ℓ) (hR : ℓ ≤ R) :
    Room m (8*R) (3*R) (3*R+2*ℓ) (ℓ/4) ℓ := by
  have he := le_mul_of_one_le_right (Nat.zero_le ℓ) (Block.width_pos m)
  have hf := Nat.mul_le_mul_right (width m) hR
  refine ⟨by omega,by omega,hℓ,?_,?_⟩ <;>
    simp only [combine,add_mul,mul_assoc] <;> omega

theorem window (b : Field e v (8*R) (8*R) L) (hℓ : 8 ≤ ℓ) (hR : ℓ ≤ R)
    (hr : b.Realizes (3*R+2*ℓ) ℓ) {E : ℝ} (hE : 0 ≤ E)
    (hp : Shielded b.P b.joint.toMeasure (ℓ/4) (combine (3*R+2*ℓ) m) (E/4)) :
    ∃ c : Chart A L m (8*R) (3*R) (3*R+2*ℓ) (ℓ/4) ℓ,
      c.Fits (e.law v (8*R)) ∧ Nonempty (c.Realization e v) ∧ c.Joint (e.law v (8*R)) E := by
  let a := b.restrict (show 3*R ≤ 8*R by omega)
  have h := room m hℓ hR
  obtain ⟨ha,ht⟩ := hp.prices hE b.reported b.stationary h.start
    (by have := h.full; omega) (combine (3*R) m)
  exact ⟨a.chart h,a.fits h,⟨a.realization h hr⟩,a.table h hE ha ht⟩

end Tilt.Field

variable {ι : Type*} {l : Filter ι} {X : ι → Type} [∀ i, MeasurableSpace (X i)]
    {e : ∀ i, Experiment (Word A m) (X i)} {start j : ℕ} {d C : ℝ}

/-- Model inputs for the weighted redraw, all with the same reference
and the same actual law of the fine spin sample. -/
def Windows (l : Filter ι) (e : ∀ i, Experiment (Word A m) (X i)) (start j : ℕ) (d C : ℝ) :=
  ∀ v ℓ, start ≤ ℓ → ∀ R, 2*64*ℓ^4 ≤ R → ∀ᶠ i in l,
    let E := Chart.errors j C d ℓ R
    ∃ L, ∃ b : Tilt.Field (e i) v (8*R) (8*R) L,
      b.Realizes (3*R+2*ℓ) ℓ ∧
      Shielded b.P b.joint.toMeasure (ℓ/4) (combine (3*R+2*ℓ) m) (E/4) ∧
      Chart.Screen (e i) v (8*R) (3*R+2*ℓ) ℓ E

theorem Windows.angular (h : Windows l e start j d C) (hs : 8 ≤ start) (hC : 0 ≤ C) :
    Angle.Angular l e 64 start j d C := by
  intro v ℓ hℓ R hR
  have h₁ := hs.trans hℓ
  have h₂ : ℓ ≤ ℓ^4 := le_self_pow₀ (by omega) (by decide)
  filter_upwards [h v ℓ hℓ R hR] with i hi
  obtain ⟨L,b,hr,hp,hb⟩ := hi
  obtain ⟨c,hc,ha,hj⟩ := b.window (E := Chart.errors j C d ℓ R) h₁ (by omega) hr (by unfold Chart.errors; positivity) hp
  exact ⟨L,ℓ/4,c,hc,ha,hj,hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed
end
