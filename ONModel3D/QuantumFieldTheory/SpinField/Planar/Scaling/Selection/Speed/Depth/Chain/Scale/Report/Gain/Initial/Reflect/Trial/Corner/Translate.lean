module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Corner.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Carry

/-! Translate a centered test to a cell of the reported word.
For the canonical reading, its untranslated spin subtraction is the
level built from the explicit generators. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial

open Finset MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Gap.Report (Test)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L R t u m n r b ℓ d : ℕ} {P : Sensor A 0 L} {κ δ : ℝ} {S T : Finset Site} {i j v : Site}
    {ν : ProbabilityMeasure Ω} {p : Reference.Letters A}
    {μ : Measure (Word A R × Ω)} [IsProbabilityMeasure μ]

theorem shifted_spins {σ τ : Ω} (i : Site)
    (hs : ∀ w, index 0 L w ∈ StatisticalMechanics.move i (box b) → σ w = τ w) :
    ∀ w ∈ (region 0 L (box b) : Set Site),
      StatisticalMechanics.shift (Block.center 0 L i) σ w =
        StatisticalMechanics.shift (Block.center 0 L i) τ w := by
  intro w hw
  have he : Block.center 0 L i + w ∈ StatisticalMechanics.move (Block.center 0 L i) (region 0 L (box b)) :=
    (mem_move _ _).mpr hw
  rw [region_move] at he
  exact hs _ (Block.mem_region.mp he)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem carry_local {H : (Site → A) → Ω → ℝ} (hH : Centered L b H) (i : Site) :
    LocalRead (R := R) L b i (fun x => carry L i H (Carrier.extend x)) := by
  intro x y σ τ hx hs
  have he : H (Reference.shift i (Carrier.extend x)) = H (Reference.shift i (Carrier.extend y)) :=
    hH.letters fun j hj => hx _ ((mem_move i j).mpr hj)
  exact (congrFun he _).trans (hH.spins _ (shifted_spins i hs))

/-- The true joint reading before taking the conditional mean. -/
def rungAt (ν : ProbabilityMeasure Ω) (P : Sensor A 0 L) (ℓ : ℕ) (i : Site) (x : Word A R) : Ω → ℝ :=
  carry L i (rung P (level ν L (gen L)) ℓ) (Carrier.extend x)

omit [Nonempty A] in
theorem rung_centered (h : Reported ν p P κ δ) (ℓ : ℕ) :
    Centered L (ℓ+1+7) (rung P (level ν L (gen L)) ℓ) :=
  centered_rung h (supported_centered (supported_level (gen_supported L))) ℓ

theorem rungAt_local (h : Reported ν p P κ δ) (ℓ : ℕ) (i : Site) :
    LocalRead (R := R) L (ℓ+1+7) i (rungAt ν P ℓ i) := carry_local (rung_centered h ℓ) i

theorem rungAt_test (h : Reported ν p P κ δ) (ℓ : ℕ) :
    ∃ B, ∀ i (x : Word A R), Stress.Fixed.Gap.Report.Test (rungAt ν P ℓ i x) B := by
  obtain ⟨B,hB⟩ := (rung_centered h ℓ).bounded
  refine ⟨B,fun i x => ⟨?_,fun _ => hB _ _⟩⟩
  exact ((rung_centered h ℓ).measurable _).comp (StatisticalMechanics.continuous_shift _).measurable

theorem rungAt_eq (h : Reported ν p P κ δ) (ℓ : ℕ) (i : Site) (x : Word A R) (σ : Ω) :
    rungAt ν P ℓ i x σ =
      cut P (Carrier.extend x) i (i + fun _ => (ℓ:ℤ)) σ -
        level ν L (gen L) (StatisticalMechanics.shift (Block.center 0 L i) σ) := by
  exact congrArg (· - level ν L (gen L) (StatisticalMechanics.shift (Block.center 0 L i) σ))
    (congrFun (congrFun (cut_carry h.repeated i fun _ => (ℓ:ℤ)) (Carrier.extend x)) σ).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect.Trial
end
