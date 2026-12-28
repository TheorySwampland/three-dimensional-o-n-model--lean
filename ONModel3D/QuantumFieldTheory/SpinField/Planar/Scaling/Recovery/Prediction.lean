module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Prediction.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Generate

/-! Uniform control of the centered pairing by finite noisy prediction.
The predictions are required only in the real spin law. The same magnetic
record then works for all meshes realizing a given weak limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction

open Critical Filter MeasureTheory Cell Scaling Stress.Fixed
open Gap.Report (Test)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

/-- Exact conditional pairing on the indicated set of physical sites. -/
def Represents (ν : ProbabilityMeasure Ω) (T : Set Site) (Y Z : Ω → ℝ) : Prop :=
  ∀ U : Ω → ℝ, Test U 1 → DependsOn U T →
    (∫ σ, Y σ * U σ ∂ν.toMeasure) = ∫ σ, Z σ * U σ ∂ν.toMeasure

/-- Uniform finite-dimensional approximation of the prediction of a
mirror test on the full spins of the original cube. No field law or
finite magnetic record occurs in this condition. -/
def Approximation (ν : ProbabilityMeasure Ω) (z : Spacing → Spacing) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ (m : ℕ) (C : ℝ) (noise : ProbabilityMeasure ℝ),
    0 < C ∧ noise.toMeasure ≪ volume ∧ ∀ᶠ a : Spacing in atBot,
      ∀ Y : Ω → ℝ, Test Y 1 → DependsOn Y (axisReflection 0 0 '' (location a ⁻¹' cube)) →
        ∃ (Z : Ω → ℝ) (W : Sample a (z a) C m) (q : (Fin m → ℝ) → ℝ),
          Test Z 1 ∧ Represents ν (location a ⁻¹' cube) Y Z ∧ Test q 1 ∧
          (∫ σ, |Z σ - W.value noise q σ| ∂ν.toMeasure) ≤ d

theorem triangle {ν : ProbabilityMeasure Ω} {X Y Z : Ω → ℝ}
    (hX : Integrable X ν.toMeasure) (hY : Integrable Y ν.toMeasure) (hZ : Integrable Z ν.toMeasure) :
    (∫ σ, |X σ - Z σ| ∂ν.toMeasure) ≤
      (∫ σ, |X σ - Y σ| ∂ν.toMeasure) + ∫ σ, |Y σ - Z σ| ∂ν.toMeasure := by
  refine le_trans ?_ (integral_add (hX.sub hY).abs (hY.sub hZ).abs).le
  exact integral_mono (hX.sub hZ).abs ((hX.sub hY).abs.add (hY.sub hZ).abs)
    fun σ => abs_sub_le _ _ _

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {b : ℕ → Cut} {ι : Type*} {l : Filter ι} {a : ι → Spacing}

theorem pairing (hS : IsRawField S) (ha : Tendsto a l atBot)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates μ b)
    (hs : Smooth.Net ν S z) (hp : Approximation ν z) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      ∀ Y : Ω → ℝ, Test Y 1 → DependsOn Y (axisReflection 0 0 '' (location (a i) ⁻¹' cube)) →
      ∀ X : Ω → ℝ, Measurable X → DependsOn X (location (a i) ⁻¹' cube) →
        (∀ σ, X σ ∈ Set.Icc (0 : ℝ) 1) →
          |∫ σ, Y σ * residual ν b j (fun τ => (z (a i)).val • S (a i) τ) X σ
            ∂ν.toMeasure| < d := by
  have hd' : 0 < d/3 := by positivity
  obtain ⟨m,C,noise,hC,hn,hp'⟩ := hp _ hd'
  filter_upwards [finite hS ha h hb hs hn m hC hd'] with j hj
  filter_upwards [hj,ha.eventually hp'] with i hi hi' Y hY hy X hX hx hX'
  obtain ⟨Z,W,q,hZ,hP,hq,hW⟩ := hi' Y hY hy
  obtain ⟨u,hu⟩ := hi W q hq
  have hF := (lattice_scaled hS z (a i)).1
  have he := hP _ ⟨measurable_residual ν b j hF hX,abs_residual ν b j _ hX'⟩
    (depends_lattice ν b j hS z (a i) (fun k => (hb.1 k).1) hx)
  refine (dual ν b j hF hX hX' (hZ.integrable ν.toMeasure) he u).trans_lt ?_
  exact (triangle (hZ.integrable ν.toMeasure)
    ((W.test (noise := noise) hq).integrable ν.toMeasure) (integrable_row ν b j hF u)).trans_lt
    ((add_le_add hW hu).trans_lt (by linarith))

theorem mirror (hS : IsRawField S) (ha : Tendsto a l atBot)
    (h : Tendsto (fun i => law ν S z (a i)) l (𝓝 μ)) (hb : Generates μ b)
    (hs : Smooth.Net ν S z) (hp : Approximation ν z) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i in l,
      ∀ X : Ω → ℝ, Measurable X → DependsOn X (location (a i) ⁻¹' cube) →
        (∀ σ, X σ ∈ Set.Icc (0 : ℝ) 1) →
          let Y := residual ν b j (fun σ => (z (a i)).val • S (a i) σ) X
          |∫ σ, Y (σ ∘ axisReflection 0 0) * Y σ ∂ν.toMeasure| < d := by
  filter_upwards [pairing hS ha h hb hs hp hd] with j hj
  filter_upwards [hj] with i hi X hX hx hX' Y
  have hF := (lattice_scaled hS z (a i)).1
  have hm : Test (reflected Y) 1 :=
    ⟨measurable_reflected (measurable_residual ν b j hF hX),
      fun _ => abs_residual ν b j _ hX' _⟩
  exact hi _ hm (depends_reflected (depends_lattice ν b j hS z (a i)
    (fun k => (hb.1 k).1) hx)) X hX hx hX'

theorem recovery (hS : IsRawField S) (h : Tendsto (law ν S z) atBot (𝓝 μ))
    (hs : Smooth.Net ν S z) (hp : Approximation ν z) :
    CubeRecovery ν S z μ := by
  obtain ⟨b,hb⟩ := generates μ
  exact ⟨b,hb,fun _ hd => mirror hS tendsto_id h hb hs hp hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Prediction
end
