module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Matrix.Subweight

/-! Pointwise comparison of a reduced row table with the corresponding tested suborder. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control

open MeasureTheory Finset Matrix Ladder Endpoint Report


open Schatten (norm Below)
open Ladder.Insert (Pick)
open Ladder.Walk (Entry)
open scoped Classical

variable {K J R L d u r m : ℕ} {s w A v : ℝ} {p : ℤ}

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {V : Finset Site} {P : Protocol ↥V K} {ι : Type}
    {𝒯 : Test i j ν R L J A P ι} {g : ℕ → Record K → SpinConfiguration N → ℝ}
    {k : ℕ} {ξ : Record K}

/-- The fourfold comparison with the test density also holds after deleting slots. -/
theorem minor_below (h : Keeping P (signal i j _) 𝒯.pass g)
    (hq : Regular (signal i j V) ν.toMeasure) (hQ : ∀ x, Walk.Tame ν.toMeasure (scaled i j ν R V x))
    (b : ι) (hk : k ≤ K) (hπ : 1/2 ≤ P.cond (signal i j _) ν.toMeasure k (g K) ξ)
    (D : Set ↥V) (S : Pick d u) (e : Fin (d+u)) (p : ℤ) :
    let Q := scaled i j ν R V
    let E := center P (signal i j V) ν.toMeasure (g K) k ξ
    let Z := Cap.table A L R p Q E (Cap.slots A R p e D) S.valᶜ
    let c := fun y : Fin u → ↥V => Cap.height A L R (d+u) p (retain S y) *
      Cap.mask (Cap.slots A R p e D) S.valᶜ (retain S y)
    Below (groupMatrix c (fun y => (⟨u,y⟩ : Entry ↥V)) ((h.walk hq).pairTable Q k ξ))
      ((4:ℝ) • (gram (fun F => P.cond (signal i j V) ν.toMeasure k
        (fun η σ => 𝒯.pass b η σ * F σ) ξ) Z).submatrix (retain S) (retain S)) := by
  intro Q E Z c
  let W := h.walk hq
  let X (y : Fin u → ↥V) := fun σ => c y * Tensor.third (W.mean k ξ) Q y σ
  have hX (y) : Walk.Tame ν.toMeasure (X y) :=
    (Walk.Tame.const _).mul (Walk.tame_third hQ _ _)
  have hE (F) (hF : Walk.Tame ν.toMeasure F) : W.mean k ξ F = E F := by
    rw [show E = denseMean P (signal i j V) ν.toMeasure k ξ
      (P.ahead (signal i j V) k (g K) ξ) from rfl,dense_kept h hq k ξ hF]
    exact keep_mean h hq k ξ hF
  have hT (y : Fin u → ↥V) : Z (retain S y) = X y := by
    funext σ
    simp only [Z,Cap.table,X,c,third_congr (Q := Q) hQ hE]
    rw [retain,Table.Partition.third_equiv E Q (keptSlot S).symm]
  have hp (η) := indicator_integrable (μ := ν.toMeasure) (𝒯.indicator b) (test_measurable 𝒯 b) η
  have hw : Integrable (fun σ => W.shadow k ξ σ / W.mass k ξ) ν.toMeasure :=
    (W.shadow_integrable k ξ).div_const _
  have key := Schatten.moment_below hw ((mark_integrable (P := P) hq k hp ξ).const_mul 4)
    (shadow_le h hq b (fun b η σ => (indicator_mem (𝒯.indicator b) η σ).1) hk ξ hπ) hX
  have e₁ : groupMatrix c (fun y => (⟨u,y⟩ : Entry ↥V)) (W.pairTable Q k ξ) =
      Matrix.of fun x y => ∫ σ, W.shadow k ξ σ / W.mass k ξ * (X x σ * X y σ) ∂ν.toMeasure := by
    ext x y
    simp only [groupMatrix,of_apply,Walk.pairTable,Walk.wide,Walk.reading]
    rw [← mul_div_assoc,← integral_const_mul,← integral_div]
    exact integral_congr_ae (ae_of_all _ fun σ => by unfold X; ring)
  have e₂ : (4:ℝ) • (gram (fun F => P.cond (signal i j V) ν.toMeasure k
      (fun η σ => 𝒯.pass b η σ * F σ) ξ) Z).submatrix (retain S) (retain S) =
      Matrix.of fun x y => ∫ σ, 4 * P.mark (signal i j V) ν.toMeasure k (𝒯.pass b) ξ σ *
        (X x σ * X y σ) ∂ν.toMeasure := by
    ext x y
    simp only [Matrix.smul_apply,smul_eq_mul,submatrix_apply,gram,of_apply,hT]
    rw [cond_mark hq k hp ((hX x).mul (hX y)),← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun σ => by ring)
  rw [e₂]
  exact e₁.symm ▸ key

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Control
end
