module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior.Bound

/-!
# The exterior functional at any specified slot

No permutation of the stress centers is needed. A slot after the
first one is measured recursively in the enlarged magnetic word.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior

open Filter Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial Fixed.Construction
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ a r : ℝ}
    {ι X E : Type*} [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ι → ℝ} {C : ℝ} {d : ℕ} {F : (ι → ℝ) → X → E}

open Stress.Geometry Insertion Insertion.Radial

open Fixed.Shell.Visitor (labels)
open Difference (MagneticSpace)

variable {B δ t : ℝ} {k m n : ℕ} {o : Point 2} {x : Config 2 k}
    {y : Config 2 m} {D : Tensor} {w : Fin k → ℝ} {f : ℝ → ℝ}

theorem Represented.raise (hf : Represented K Δ B D a δ C d f)
    (hd : 0 < δ) (h₁ : δ ≤ 1) (hC : 0 ≤ C) {e : ℕ} (he : d ≤ e) :
    Represented K Δ B D a δ C e f := by
  obtain ⟨T,hT,hf⟩ := hf
  have hm := pow_le_pow_right₀ ((one_le_inv₀ hd).mpr h₁) he
  exact ⟨T,hT.trans (mul_le_mul_of_nonneg_left hm hC),hf⟩

theorem slot (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ha : 0 < a) (hu : a ≤ 1)
    (B : ℝ) (A : Fin k → Tensor) (m : ℕ) (i : Fin k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ} {x : Config 2 k} {y : Config 2 m} {w : Fin k → ℝ},
      SpacingData a δ x y → (∀ j, j ≠ i → w j ∈ Set.Icc δ (2*a)) →
      ∀ l : Fin m → Fin 2, Represented K Δ B (A i) a δ C (7*k+2*m)
        (fun t => split K Δ B k A x (Function.update w i t) m l y) := by
  induction k generalizing m with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    cases i using Fin.cases with
    | zero =>
      have hC := total_nonneg (by positivity : 0 < (4*a)⁻¹) Δ B (Fin.tail A) m
      refine ⟨_,hC,?_⟩
      intro δ x y w hs hw l
      have hb := active_bound hν hS h hu hs.start.1 hs.start.2 (w := Fin.tail w)
        (fun j => hw _ (Fin.succ_ne_zero j)) B (A 0) (Fin.tail A) l
      refine (hb.raise hs.positive (hs.small.trans hu) hC
        (show 7*k+2*m ≤ 7*(k+1)+2*m by omega)).congr ?_
      intro t _ _
      rw [split,Function.update_self,Fin.tail_update_zero]
      rfl
    | succ i =>
      obtain ⟨C,hC,hr⟩ := ih (Fin.tail A) (m+2) i
      refine ⟨(∑ u, amount Δ B (A 0) u) * C,
        mul_nonneg (Finset.sum_nonneg fun _ _ => amount_nonneg ..) hC,?_⟩
      intro δ x y w hs hw l
      have h₀ := hw 0 (Fin.succ_ne_zero _).symm
      let g (u : Index) (t : ℝ) := split K Δ B k (Fin.tail A) (Fin.tail x)
        (Function.update (Fin.tail w) i t) (m+2) (labels l u) (pair (w 0) (x 0,y) u)
      have hh (u : Index) : Represented K Δ B (A i.succ) a δ C (7*k+2*(m+2)) (g u) :=
        hr (w := Fin.tail w) (hs.step h₀.1 h₀.2 u)
          (fun j hj => hw j.succ (fun e => hj (Fin.succ_injective _ e))) (labels l u)
      rw [show 7*(k+1)+2*m = 3+(7*k+2*(m+2)) by omega]
      refine (Represented.combine (by linarith [h.lower] : 0 ≤ Δ) (by linarith [h.upper])
        hs.positive (hs.small.trans hu) h₀.1 (A 0) hh).congr ?_
      intro t _ _
      rw [split,Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.tail_update_succ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Exterior
end
