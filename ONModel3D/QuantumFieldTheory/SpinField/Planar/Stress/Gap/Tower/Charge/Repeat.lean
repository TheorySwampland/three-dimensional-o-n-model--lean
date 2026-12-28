module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Acts
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Bracket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Bracket

/-! # The conformal Lie bracket from nested local charges -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V W : Point 2 → Point 2} {f g k : Point 2 → ℝ} {x u : Point 2}

open Repeat
open Tier (Space)
open Tier.Ward (Velocity)
open Grading (Action Form)
open Shell.Visitor (Schedule)
open Construction.Response (mesh)

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ρ : E → ι}
    {A : Action E} {G : Space → Form E} {R : ℕ → ℕ+} {Δ B C : ℝ} {z : Spacing → Spacing}

/-- Both orders are evaluated on the same pair of separated insertions.
Transport of the middle layer contributes the negative Lie bracket. -/
theorem Acts.bracket (h : Acts H τ ρ A G) (hn : Tendsto n atTop atTop)
    (hs : Schedule Δ B z (mesh ∘ n) R C) (hH : PointSource.Joint ν Y H)
    (hτ : ∀ t, (Y (τ t)).X = (PointSource.stress hn hs (Insertion.pair t)).X)
    (ha : Adjoins H τ ρ A) (he : Empty H τ) (ht : StressLaw H τ) :
    Tier.Ward.Bracket A G := by
  intro u hu x y
  have hp : point u ≠ 0 := (map_ne_zero_iff point point.injective).mpr hu
  have hi : Function.Injective (![0,point u] : Config 2 2) :=
    Matrix.injective_pair_iff_ne.mpr hp.symm
  obtain ⟨f,g,k,hf,hg,hk,h₁,h₂⟩ := three_layers hi 0
  obtain ⟨L,hL⟩ := linear hH τ ![ρ x,ρ y] hi hg.smooth hg.compact hg.flat 0
  have hl (V : Point 2 → Point 2) (hV : ContDiff ℝ ∞ V) :
      L V = charge H τ ![ρ x,ρ y] ![0,point u] V g := by
    simpa only [sub_zero] using hL V hV
  refine ⟨L,fun v => (hl _ v.smooth).trans (h u hu x y v _ hg),?_⟩
  intro v w
  have ha₁ := repeated (y := ![point u]) hH hn ha v w x ![ρ y] hi hf hg h₁
  have ha₂ := repeated (y := ![point u]) hH hn ha w v x ![ρ y] hi hg hk h₂
  rw [map_sub,LinearMap.sub_apply,← h u hu (w.act A x) y v _ hf,
    ← h u hu (v.act A x) y w _ hg,hl _ (bracket_smooth v.smooth w.smooth)]
  exact (congrArg₂ (· - ·) ha₁ ha₂).trans
    ((commutator hH hn ht ![ρ x,ρ y] hi v.smooth v.killing w.smooth hf hg hk h₁ h₂).trans
      (tensor_bracket hn hs hH hτ he ![ρ x,ρ y] hi v.smooth v.killing w.smooth w.killing
        hg.smooth hg.compact hg.flat))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
