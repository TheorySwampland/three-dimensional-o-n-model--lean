module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Hit.Terminal

/-! Relate a last-generation observation to the word and spins of
the repeated sensor. Only the local word needs to be recoverable.
Earlier angle disclosures cover every omitted cell of the key. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Raw (Draw Evidence Weight Probe)
open Frontier (Bounded)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index)
open Recovery.Letter (Word)
open LayerBridge.Exterior (read)
open UniqueCFT.Report (Law)
open Carrier (Reported words)
open Reflect.Trial (key samples)
open scoped Classical ENNReal ProbabilityTheory

variable {B W Y : Type} [Fintype B] [Nonempty B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {p : Reference.Letters B}
    {ℓ N t : ℕ} {P : Recovery.Letter.Sensor B 0 ℓ}
    {Λ H R S T : Finset Site} {w : Weight Λ W} {f : W → Y} {i : Site}
    {κ δ θ : ℝ}
local notation "Ω" => SpinConfiguration 2

structure Ground (w : Weight Λ W) (ν : ProbabilityMeasure Ω) (P : Recovery.Letter.Sensor B 0 ℓ)
    (N : ℕ) (H R S T : Finset Site) (i : Site) (t : ℕ) (f : W → Y) where
  word : W → Word B N
  onto : Function.Surjective word
  local_eq : ∀ x y, word x = word y → f x = f y
  earlier : ∀ x y, f x = f y → ∀ j : ↥(box N), j.val ∈ StatisticalMechanics.move i (box t) →
    word x j = word y j
  center : S ⊆ tile 0 ℓ i
  cover : ∀ j, index 0 ℓ j ∈ StatisticalMechanics.move i (box t) \ T → j ∈ Λ ∧ j ∈ H
  outer : ∀ j ∈ H ∪ R, index 0 ℓ j ∉ T
  sample : ∀ g : Pattern 2 Λ × Word B N → ℝ, Bounded g →
    (∫ x, g (x.1,word x.2) ∂w.law) =
      ∫ σ, (Law.array (fun j : ↥(box N) => P.read σ j.val)).mean
        (fun y => g (read Λ σ,y)) ∂ν.toMeasure

namespace Ground

variable (a : Ground w ν P N H R S T i t f)

def lift (q : Word B N × Ω) : Draw Λ W := (read Λ q.2,Function.surjInv a.onto q.1)

omit [Nonempty B] [Fintype W] [MeasurableSingletonClass W] in
theorem measurable : Measurable a.lift :=
  ((Finset.measurable_restrict Λ).comp measurable_snd).prodMk
    ((measurable_of_finite (Function.surjInv a.onto)).comp measurable_fst)

omit [MeasurableSingletonClass B] in
theorem recover (x y : Word B N × Ω)
    (h : (terminal w f H R S).known.same (a.lift x) (a.lift y)) :
    key ℓ t T i x = key ℓ t T i y := by
  have hh := terminal_known.mp h
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · have he := a.earlier _ _ hh.2 j
    unfold lift at he
    simp only [Function.surjInv_eq a.onto] at he
    by_cases hj : j.val ∈ StatisticalMechanics.move i (box t)
    · simpa only [key,ite_eq_left hj] using he hj
    simp only [key,ite_eq_right hj]
  by_cases hj : index 0 ℓ j ∈ StatisticalMechanics.move i (box t) \ T
  · obtain ⟨h₁,h₂⟩ := a.cover j hj
    simp only [key,ite_eq_left hj]
    exact hh.1 ⟨j,h₁⟩ h₂
  simp only [key,ite_eq_right hj]

omit [MeasurableSingletonClass B] [Nonempty B] in
theorem exterior (x : Word B N × Ω) (τ : Ω)
    (h : ∀ j, index 0 ℓ j ∉ T → τ j = x.2 j) :
    (terminal w f H R S).wall.same (a.lift x) (a.lift (x.1,τ)) :=
  ⟨fun j hj => (h _ (a.outer j.val hj)).symm,(terminal w f H R S).wall.equiv.refl _⟩

omit [MeasurableSingletonClass B] [Nonempty B] in
theorem reveal (x y : Word B N × Ω) (he : (terminal w f H R S).known.same (a.lift x) (a.lift y))
    (h : ∀ j ∈ tile 0 ℓ i, x.2 j = y.2 j) :
    (terminal w f H R S).read.view (a.lift x) = (terminal w f H R S).read.view (a.lift y) :=
  terminal_read.mpr ⟨he,fun _ hj => h _ (a.center hj)⟩

end Ground

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
