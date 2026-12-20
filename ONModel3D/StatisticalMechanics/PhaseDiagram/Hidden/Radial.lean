module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Variation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden.Projection

/-! The radial identity in continuity/resample.md, lines 124–134.
Sum the local rotations over the Cartesian product of the retained
coordinate set and the hidden pair. Each incident bond occurs once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden

open MeasureTheory
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical.Activation (Record pr)
open QuantumFieldTheory.SpinField.Critical.Cut (continuous_cross)

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

def outerSquare (x : Site) (U : Record i j) : ℝ := ‖(U x).val‖^2

def planePair (i j : Fin N) (x y : Site) (σ : SpinConfiguration N) : ℝ :=
  (σ x).val i * (σ y).val i + (σ x).val j * (σ y).val j

theorem continuous_outerSquare (x : Site) : Continuous (outerSquare (i := i) (j := j) x) :=
  (continuous_subtypeVal.comp (continuous_apply x)).norm.pow 2

theorem continuous_planePair (i j : Fin N) (x y : Site) : Continuous (planePair i j x y) :=
  (continuous_cross i i x y).add (continuous_cross j j x y)

theorem sum_outerSquare (hij : i ≠ j) (x : Site) (σ : SpinConfiguration N) :
    (∑ k ∈ (Finset.univ.erase i).erase j, ((σ x).val k)^2) = outerSquare x (pr i j σ) := by
  simp only [outerSquare,pr,sq,sum_erase_pair_eq_inner hij,real_inner_self_eq_norm_sq]

theorem one_sub_outerSquare (hij : i ≠ j) (x : Site) (σ : SpinConfiguration N) :
    1 - outerSquare x (pr i j σ) = ((σ x).val i)^2 + ((σ x).val j)^2 := by
  unfold outerSquare pr
  linarith only [norm_spinProj_sq_add hij (σ x)]

theorem hidden_variation (hg : IsGibbsState β ν) (hij : i ≠ j) (x : Site) :
    (∫ σ, (((Finset.univ.erase i).erase j).card : ℝ) * (1 - outerSquare x (pr i j σ)) -
      2 * outerSquare x (pr i j σ) ∂ν.toMeasure) =
    β * ∫ σ, ∑ e ∈ incidentBonds {x},
      (outerSquare x (pr i j σ) * planePair i j x (far x e) σ -
        (1 - outerSquare x (pr i j σ)) *
          ⟪(pr i j σ x).val,(pr i j σ (far x e)).val⟫_ℝ) ∂ν.toMeasure := by
  let A := (Finset.univ.erase i).erase j
  let B : Finset (Fin N) := {i,j}
  let P := A ×ˢ B
  let a (k : Fin N) (σ : SpinConfiguration N) := ((σ x).val k)^2
  let b (k : Fin N) (e : LatticeBond) (σ : SpinConfiguration N) :=
    (σ x).val k * (σ (far x e)).val k
  let L (p : Fin N × Fin N) (σ : SpinConfiguration N) := a p.2 σ - a p.1 σ
  let R (p : Fin N × Fin N) (σ : SpinConfiguration N) :=
    ∑ e ∈ incidentBonds {x}, (a p.1 σ * b p.2 e σ - a p.2 σ * b p.1 e σ)
  have ha (k : Fin N) : Continuous (a k) :=
    ((EuclideanSpace.proj k).continuous.comp (continuous_spin N x)).pow 2
  have hb (k : Fin N) (e : LatticeBond) : Continuous (b k e) := continuous_cross k k x (far x e)
  have hL (p) : Continuous (L p) := (ha _).sub (ha _)
  have hR (p) : Continuous (R p) := continuous_finsetSum _ fun e _ =>
    ((ha _).mul (hb _ e)).sub ((ha _).mul (hb _ e))
  have hw (p) (hp : p ∈ P) :
      (∫ σ, L p σ ∂ν.toMeasure) = β * ∫ σ, R p σ ∂ν.toMeasure := by
    refine pair_variation hg (i := p.1) (j := p.2) ?_ x
    simp only [P,Finset.mem_product,A,B,Finset.mem_erase,Finset.mem_insert,
      Finset.mem_singleton] at hp
    exact hp.2.elim (fun h => h.symm ▸ hp.1.2.1) (fun h => h.symm ▸ hp.1.1)
  have hsum := Finset.sum_congr rfl hw
  rw [← integral_finsetSum _ (fun p _ => (hL p).integrable_of_hasCompactSupport
      (.of_compactSpace _)),← Finset.mul_sum,
    ← integral_finsetSum _ (fun p _ => (hR p).integrable_of_hasCompactSupport
      (.of_compactSpace _))] at hsum
  have hA (σ) : (∑ k ∈ A, a k σ) = outerSquare x (pr i j σ) := sum_outerSquare hij x σ
  have hB (σ) : (∑ k ∈ B, a k σ) = 1 - outerSquare x (pr i j σ) :=
    (Finset.sum_pair hij).trans (one_sub_outerSquare hij x σ).symm
  have hc : (B.card : ℝ) = 2 := by simp [B,hij]
  have hl (σ) : (∑ p ∈ P, L p σ) =
      A.card * (1 - outerSquare x (pr i j σ)) - 2 * outerSquare x (pr i j σ) := by
    simp only [P,L,Finset.sum_product,Finset.sum_sub_distrib,Finset.sum_const,
      nsmul_eq_mul,← Finset.mul_sum,hA,hB,hc,mul_sub]
  have hr (σ) : (∑ p ∈ P, R p σ) =
      ∑ e ∈ incidentBonds {x},
        (outerSquare x (pr i j σ) * planePair i j x (far x e) σ -
          (1 - outerSquare x (pr i j σ)) *
            ⟪(pr i j σ x).val,(pr i j σ (far x e)).val⟫_ℝ) := by
    unfold R
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hu : (∑ k ∈ A, b k e σ) =
        ⟪(pr i j σ x).val,(pr i j σ (far x e)).val⟫_ℝ :=
      sum_erase_pair_eq_inner hij _ _
    have hv : (∑ k ∈ B, b k e σ) = planePair i j x (far x e) σ := Finset.sum_pair hij
    simp only [P,Finset.sum_product,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,
      hu,hv,hA,hB]
  simpa only [hl,hr] using hsum

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Hidden
end
