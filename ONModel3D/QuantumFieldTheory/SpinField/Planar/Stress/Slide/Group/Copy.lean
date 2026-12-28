module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-!
# Writing reflection squares as mixed products

The reflected deletion factors and the reflected test are both carried
by the image of their original block. A reflected central insertion goes
to the reflected origin with the shape reflected at zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group

open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {K L : Type} {i : Fin 3} {h : ℤ}

def copies (B : K → Block) (i : Fin 3) (h : ℤ) : K ⊕ K → Block :=
  Sum.elim B (fun k => (B k).reflect i h)

def poles (L : Type) (i : Fin 3) (h : ℤ) : L ⊕ L → Site :=
  Sum.elim (fun _ => 0) (fun _ => (Normal.axis i).mirror (2*h) 0)

def marks (L : Type) (i : Fin 3) (Z : Observable) : L ⊕ L → Observable :=
  Sum.elim (fun _ => Z) (fun _ => flip i 0 Z)

def marked (L : Type) [Fintype L] (Z W : Observable) : Observable :=
  fun σ => (∏ _ : L, Z σ) * W σ

theorem marks_continuous {Z : Observable} (hZ : Continuous Z)
    (l : L ⊕ L) : Continuous (marks L i Z l) := by
  cases l
  · exact hZ
  · exact hZ.comp (continuous_pi fun x => continuous_apply _)

theorem marks_depend {s : ℕ} {Z : Observable} (hs : DependsOn Z (box s : Set Site))
    (l : L ⊕ L) : DependsOn (marks L i Z l) (box s : Set Site) := by
  cases l
  · exact hs
  · let n := Normal.axis i
    intro σ τ he
    change Z (σ ∘ n.mirror (2*0)) = Z (τ ∘ n.mirror (2*0))
    rw [mul_zero]
    refine hs fun x hx => he (n.mirror 0 x) ?_
    have hd := (n.mirror_isometry 0).dist_eq x 0
    rw [show n.mirror 0 0 = 0 by simp,dist_zero_right,dist_zero_right] at hd
    exact Critical.mem_box_norm.mpr (hd.trans_le (Critical.mem_box_norm.mp hx))

theorem prediction_marks (s : ℕ) (Z : Observable) (l : L ⊕ L) :
    prediction (marks L i Z l) s = prediction Z s := by
  cases l
  · rfl
  · change prediction (fun σ => Z (σ ∘ (Normal.axis i).mirror (2*0))) s = _
    rw [mul_zero,prediction_mirror]

theorem pole_evaluation (i : Fin 3) (h : ℤ) (Z : Observable) (σ : SpinConfiguration 2) :
    flip i 0 Z (moveSpin ((Normal.axis i).mirror (2*h) 0) σ) =
      Z (σ ∘ (Normal.axis i).mirror (2*h)) := by
  let n := Normal.axis i
  change Z (moveSpin (n.mirror (2*h) 0) σ ∘ n.mirror (2*0)) = _
  apply congrArg Z
  funext x
  change σ (n.mirror (2*h) 0 + n.mirror (2*0) x) = σ (n.mirror (2*h) x)
  rw [mul_zero,n.mirror_zero,n.mirror_eq,n.mirror_eq,map_zero,zero_smul,sub_zero,add_zero]

variable [Fintype K] [Fintype L] {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem pair_mixed (hν : IsFreeBoundaryState betaChi ν) (B : K → Block)
    (L : Type) [Fintype L] (i : Fin 3) (h : ℤ) (Z : Observable) :
    pair ν i h (marked L Z (word ν B)) (marked L Z (word ν B)) =
      ∫ σ, (∏ l, marks L i Z l (moveSpin (poles L i h l) σ)) *
        (∏ k, Door.factor ν (copies B i h k).bonds σ * (copies B i h k).test σ)
        ∂ν.toMeasure := by
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  change marked L Z (word ν B) σ * marked L Z (word ν B) (σ ∘ (Normal.axis i).mirror (2*h)) =
    _ * (∏ k, (copies B i h k).value ν σ)
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  have hz : moveSpin 0 σ = σ := by funext x; simp [moveSpin]
  simp only [marks,poles,copies,Sum.elim_inl,Sum.elim_inr,hz,pole_evaluation,marked,
    word,Block.value_reflect hν]
  exact mul_mul_mul_comm _ _ _ _

theorem marks_bound {Z : Observable} {s : ℕ} {R : ℝ} (hZ : prediction Z s ≤ R) :
    (∏ l, prediction (marks L i Z l) s) ≤ R ^ Fintype.card (L ⊕ L) := by
  simp only [prediction_marks, Finset.prod_const,Finset.card_univ]
  exact pow_le_pow_left₀ (prediction_nonneg _ _) hZ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell.Slide.Group
end
