module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Prediction.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Prediction at a moving set of observed lattice sites

The noise sample may use any compact subset of the magnetic region.
Each initial record eventually uses only the physical sites on which
the local test depends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Prediction

open Critical Filter MeasureTheory Scaling Cell Stress.Fixed QFTInfra.Foundation
open Recovery.Prediction (triangle)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {b : ℕ → Cut} {D : Set (Point 2)} {a : ℕ → Spacing}
    {A : ℕ → Set Site} {Tests : ℕ → (Ω → ℝ) → Prop} {d : ℝ}

theorem available (hS : IsRawField S) (z : Spacing → Spacing)
    (hb : Generates D μ b) (hA : Contains D a A) (j : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ k : Fin j,
      DependsOn (fun σ => ((z (a i)).val • S (a i) σ) (b k.val).test) (A i) := by
  refine eventually_all.mpr fun k => ?_
  let f := (b k.val).test
  filter_upwards [hA f (hb.1 k.val).1] with i hi σ τ he
  apply ((lattice_scaled hS z (a i)).2 σ f).unique
  apply ((lattice_scaled hS z (a i)).2 τ f).congr_fun
  intro x
  by_cases hx : x ∈ A i
  · rw [he x hx]
  have hz : f (location (a i) x) = 0 :=
    Function.notMem_support.mp fun h => hx (hi (subset_tsupport _ h))
  unfold location at hz
  simp [hz]

theorem pairing (hS : IsRawField S) (ha : Tendsto a atTop atBot)
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (hb : Generates D μ b)
    (hs : Block.Smooth.Net D ν S z) (hp : Approximation ν D z a A Tests)
    (hA : Contains D a A) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      ∀ Y : Ω → ℝ, Tests i Y →
      ∀ X : Ω → ℝ, Measurable X → DependsOn X (A i) →
        (∀ σ, X σ ∈ Set.Icc (0:ℝ) 1) →
          |∫ σ, Y σ * residual ν b j (fun τ => (z (a i)).val • S (a i) τ) X σ
            ∂ν.toMeasure| < d := by
  have hd' : 0 < d/3 := by positivity
  obtain ⟨U,m,C,noise,hU,hu,hC,hn,hp'⟩ := hp _ hd'
  filter_upwards [finite hS ha h hb hs hU hu hn m hC hd'] with j hj
  filter_upwards [hj,hp',available hS z hb hA j] with i hi hi' hi'' Y hY X hX hx hX'
  obtain ⟨Z,W,q,hZ,hP,hq,hW⟩ := hi' Y hY
  obtain ⟨u,hu'⟩ := hi W q hq
  have hF := (lattice_scaled hS z (a i)).1
  have he := hP _ ⟨measurable_residual ν b j hF hX,abs_residual ν b j _ hX'⟩
    (depends ν b j hx hi'')
  refine (dual ν b j hF hX hX' (hZ.integrable ν.toMeasure) he u).trans_lt ?_
  exact (triangle (hZ.integrable ν.toMeasure)
    ((W.test (noise := noise) hq).integrable ν.toMeasure) (integrable_row ν b j hF u)).trans_lt
    ((add_le_add hW hu').trans_lt (by linarith))

theorem uniform (hS : IsRawField S) (ha : Tendsto a atTop atBot)
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (hb : Generates D μ b)
    (hs : Block.Smooth.Net D ν S z) (hp : Approximation ν D z a A Tests)
    (hA : Contains D a A)
    (hy : ∀ i Y, Tests i Y → Measurable Y ∧ ∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop, ∀ Y : Ω → ℝ, Tests i Y →
      let F := Strong.Mesh.field S z (a i)
      (∫ σ, ((ν.toMeasure[Y | information (A i)]) σ -
        mean ν b j F Y (read b j (F σ)))^2 ∂ν.toMeasure) < d := by
  filter_upwards [pairing hS ha h hb hs hp hA hd] with j hj
  filter_upwards [hj,available hS z hb hA j] with i hi hv Y hY F
  have hF : Measurable F := (lattice_scaled hS z (a i)).1
  exact Strong.Dual.bound ν b j hF (depends_read b j hv)
    (hy i Y hY).1 (hy i Y hY).2 (hi Y hY)

theorem signed (hS : IsRawField S) (ha : Tendsto a atTop atBot)
    (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ)) (hb : Generates D μ b)
    (hs : Block.Smooth.Net D ν S z) (hp : Approximation ν D z a A Tests)
    (hA : Contains D a A) (hy : ∀ i Y, Tests i Y → Gap.Report.Test Y 1) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop, ∀ Y : Ω → ℝ, Tests i Y →
      let F := Strong.Mesh.field S z (a i)
      (∫ σ, ((ν.toMeasure[Y | information (A i)]) σ -
        mean ν b j F Y (read b j (F σ)))^2 ∂ν.toMeasure) < d := by
  filter_upwards [pairing hS ha h hb hs hp hA (half_pos hd)] with j hj
  filter_upwards [hj,available hS z hb hA j] with i hi hv Y hY F
  have hF : Measurable F := (lattice_scaled hS z (a i)).1
  exact (Strong.Dual.signed ν b j hF (depends_read b j hv)
    (hy i Y hY).1 (hy i Y hY).2 (hi Y hY)).trans_eq (by linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Prediction
end
