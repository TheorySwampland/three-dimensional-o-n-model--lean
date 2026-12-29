module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Unbounded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast.Mixed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Outside
import Mathlib.Tactic.Linarith

/-! Each accuracy gives one bounded vector in the ordinary local
space. Its pairings with all exterior words have the same cutoff
estimate, even though the chosen lattice subsequence can depend on
the accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress (position)
open NonGaussian.Harmonic.Pair (axisPoint)
open Contact (innerRadius project ScalarTest)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Exterior)
open Planar.Recovery (location)
open Infrared.Moving (sample scaledMesh scaledUnit word)
open Stress.Shear.Net (Space localSpace)
open Stress.Shear.Net.Window (raw)
open Infrared.Moving (unitLaw)
open FirstZero.Ball (integrate)
open Critical.Interaction
open scoped InnerProductSpace

variable {S : LatticeFamily} {Q : FieldLaw 2} {b : ℕ → Length.Band} {a z : ℕ → Spacing}
    {D η c C Δ ε : ℝ} {X : ℕ → Table} {F : Entries}

def Words (hS : IsRawField S) (b : ℕ → Length.Band) (a z : ℕ → Spacing)
    (X : ℕ → Table) (F : Entries) : Prop :=
  ∀ i j (A : Block), Exterior A →
    Tendsto (fun k => ∫ σ, X k i j σ * sample hS (a k) (z k) (word A) σ
        ∂(XY.freeState (b k)).toMeasure) atTop
      (𝓝 (integrate (fun y => (Real.sqrt 2)^A.n * F A.n A.l y i j 0) A.f))

theorem estimate (hS : IsRawField S) (h : Realization S b a z Q)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hs : Scales Q Δ) (hr : FirstZero.RegularLaw (unitLaw Q))
    (hD : 0 < D) (hX : Samples b a z X F D) (hw : Words hS b a z X F)
    (i j : Fin 3) (hε : 0 < ε) :
    ∃ u : localSpace (unitLaw Q) 0 1, ‖u‖ ≤ 2*D ∧
      ∀ A : Block, Exterior A → ∀ L : ℝ, (∀ᶠ k in atTop,
        (∫ σ, (sample hS (a k) (z k) (word A) σ)^4 ∂(XY.freeState (b k)).toMeasure) ≤ L) →
      ∀ M > (0:ℝ),
        |integrate (fun y => (Real.sqrt 2)^A.n * F A.n A.l y i j 0) A.f -
          ⟪u.val,raw hr.products A⟫_ℝ| ≤ ε*M + (D^2 + (2*D)^2 + L)/M := by
  have hv := projected hX h.fine i j
  obtain ⟨p,hp⟩ := recurring hS (Infrared.Moving.scale h hS hs size)
    hg hη hc hC (cutoff a) hD hε hv
  obtain ⟨u,hu,hl,_⟩ := realize_scaled h hS hr p Δ size le_rfl
  refine ⟨u,le_of_sq_le_sq (le_of_tendsto_of_frequently hl (hp.mono fun _ hk => hk.1))
    (by positivity),?_⟩
  intro A hA L hL M hM
  have hm := mixed_word_scaled h hS hr p Δ size hu A
  refine le_of_tendsto_of_frequently ((hw i j A hA).sub hm).abs ?_
  have ht := ((hv.and (paired hX h.fine (cutoff a) i j)).and (exterior hS a z hA)).and hL
  refine (hp.and_eventually ht).mono ?_
  rintro k ⟨⟨h₂,ha⟩,⟨⟨⟨hx,he⟩,hb⟩,h₃⟩⟩
  let f := evaluate hS (scaledMesh size (a k)) (scaledUnit Δ size (z k)) p
  let Z := sample hS (a k) (z k) (word A)
  have hq := ha.moment hx.1 f.continuous Z.continuous hb hM hx.2.2 h₂ h₃
  rw [he Z Z.continuous hb] at hq
  exact hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Forecast
end
