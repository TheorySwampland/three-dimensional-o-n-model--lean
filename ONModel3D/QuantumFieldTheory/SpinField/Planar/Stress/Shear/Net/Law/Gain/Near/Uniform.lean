module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Near.Loss
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Far
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain.Source

/-!
# Uniform estimates at every nested pair of radii
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain

open Critical MeasureTheory Filter
open scoped Topology
open QFTInfra.Foundation Fixed.Construction Fixed.Construction.Mesh
open Fixed.Construction.Posterior StatisticalMechanics.PhaseDiagram

namespace Near


variable {ν : Grid.Law} {W : Grid.Window} {k ℓ : ℕ} {d L M D a p P : ℝ}

def Comparison (ν : Grid.Law) (W : Grid.Window) (k : ℕ) (d : ℝ) (ℓ : ℕ)
    {L M : ℝ} (hle : L ≤ M) (E : ℝ) : Prop :=
  ∀ (x : Point 2) (g : SpinGroup 3) (n : ℕ), n = 2 ∨ n = 3 →
    Root.Trim.MeanClose Height.law.toMeasure
      (row W ν k d ℓ M x g) (row W ν k d ℓ L x g)
      (Grid.Net.includeIndex k hle) ν L n E ∧
    Root.Trim.MeanTail Height.law.toMeasure (row W ν k d ℓ M x g) ν M L n E

theorem trivial_comparison
    (h : ∀ (R : ℝ) (x : Point 2) (g : SpinGroup 3),
      Grid.MeasurablePlan R (row W ν k d ℓ R x g)) (hle : L ≤ M) : Comparison ν W k d ℓ hle 2 := by
  intro x g n hn
  have hT := h M x g
  have hU := h L x g
  constructor
  · intro i _ b
    have hv := Root.Trim.variation_test ν (Grid.Net.includeIndex k hle) hT hU i b
    exact (le_abs_self _).trans (hv.mean Height.law.toMeasure)
  · intro i _
    let z : Fin n := ⟨0,by omega⟩
    refine ⟨z,fun b => ?_⟩
    have hd := Root.Trim.distance_test ν hT i b z
    exact (le_abs_self _).trans (hd.mean Height.law.toMeasure)

theorem widen {E F : ℝ} (hle : L ≤ M) (h : Estimate ν W k d ℓ hle E) (hef : E ≤ F) :
    Estimate ν W k d ℓ hle F := by
  intro x g n hn
  obtain ⟨h₁,h₂⟩ := h x g n hn
  exact ⟨fun i hi b => (h₁ i hi b).trans hef,fun i hi b => (h₂ i hi b).trans hef⟩

theorem uniform (hk : 4 ≤ (k:ℝ)) (ha : 0 < a) (hD : 0 ≤ D)
    (hsec : Root.Nets.SectorBound ν W k d a D p) (hP : 0 ≤ P)
    (hrow : ∀ (ℓ : ℕ) (R : ℝ) (x : Point 2) (g : SpinGroup 3),
      Grid.MeasurablePlan R (row W ν k d ℓ R x g))
    (estimate : ∀ {L M : ℝ} {ℓ : ℕ} {E : ℝ}, 1 ≤ L → ∀ hle : L ≤ M, 4 ≤ (ℓ:ℝ) →
      Comparison ν W k d ℓ hle E → Estimate ν W k d ℓ hle (P * M^12 * Real.sqrt E)) :
    Source ν W k d := by
  obtain ⟨L₀,hlarge⟩ := pair_of_sector hk hsec
  obtain ⟨L₁,C,q,hlo,hC,hq,hcost⟩ := absorb ha hD hP p L₀
  refine ⟨C,q,hC,hq,?_⟩
  intro L M hL hle hM
  let E := if L₁ ≤ L then D * M^p * Real.exp (-(a*M)) else 2
  have he : ∀ᶠ ℓ : ℕ in atTop, Comparison ν W k d ℓ hle E := by
    unfold E
    split
    next h => exact hlarge L M (hlo.trans h) hle hM
    next => exact Eventually.of_forall fun _ => trivial_comparison (hrow _) hle
  filter_upwards [he, eventually_ge_atTop 4] with ℓ he hℓ
  exact widen hle (estimate hL hle (by exact_mod_cast hℓ) he) (hcost L M hL hle hM)

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Gain
end
