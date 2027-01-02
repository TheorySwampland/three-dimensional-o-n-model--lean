module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Decay.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Fee.Window

/-! Select the small exponent after the depth multiplier so that each shell pays an arbitrarily small fraction of the logarithmic window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay

open Critical Filter Finset MeasureTheory Real PowerSeries Network
open WordJet (Direction testNorm)
open Network.Flow (Frame Tuning)
open QFTInfra.Foundation (Point radius)
open Lag.Puncture.Tile (address)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Lag.Endcap
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {N : Tuning κ} {i : Fin F.ends.count}
    {m j n k : ℕ} {g a : Spacing} {c : Site} {z : Point 2}

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X}
    {V : ℕ → ∀ j : ℕ, X → X → (↥(box (j^2)) → A) → Direction}
    {mark : Fin 2 → A → ℝ} {s : ℕ} {x y : X}

variable {l : Filter ℕ} {w : ℕ → ℝ}

theorem Bounded.window (h : Bounded l w F N mark U V) (hw : Meet.PositiveScale l w) (k : ℕ) :
    ∃ δ > (0:ℝ), ∀ B : ℕ, ∀ᶠ D : ℕ in atTop, ∀ ε > (0:ℝ), ∀ᶠ s in l,
    let j := Meet.depth w D s
    ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
    ∀ t : ℤ, |(t:ℝ)| ≤ B*Meet.window w s →
    ∀ n : ℕ, (n:ℝ) ≤ B*Meet.window w s → ∀ i : Fin F.ends.count, ∀ k' ≤ k,
      let f := column F mark U V s j x y (F.tone t) i k'
      let Z := shell F N (F.tone t) n
      IntegrableOn f Z ∧ (∫ z in Z, |f z|) ≤ exp (ε*Meet.window w s-δ*n) := by
  obtain ⟨δ,hδ,hb⟩ := h k
  refine ⟨δ,hδ,?_⟩
  intro B
  filter_upwards [hb B,eventually_ge_atTop 1] with D hd hD ε he
  filter_upwards [hd (ε*Fee.small D) (mul_pos he (Fee.small_mem D).1),Fee.time hw hD]
    with s hh htime j x y hx hy t ht n hn i k' hk f Z
  have hp := hh x y hx hy t ht n hn i k' hk
  refine ⟨hp.1,hp.2.trans (exp_le_exp.mpr (sub_le_sub ?_ le_rfl))⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left htime.2.2 he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Decay
end
