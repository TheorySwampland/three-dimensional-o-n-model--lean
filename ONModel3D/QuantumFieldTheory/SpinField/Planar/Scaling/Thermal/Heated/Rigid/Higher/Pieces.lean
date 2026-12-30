module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Ground.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Word

/-! Disjoint predictions in higher moments. Take the power after
the separate updates and before the comparison with the free cubes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open Critical Stress Finset
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Detect (gibbsAverage freeCube Row)
open NonGaussian (betaChi)
open Dose.Prediction (Clear Apart)
open Insertion (Products walls walls_bounded walls_depends average_translate)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Truncate (high Strong high_nonneg high_pow high_le_one high_wall)

variable {β : ℝ} {S R r : ℕ} {l : Observable → ℝ} {N C : ℝ}


theorem pieces :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ β ∈ Set.Icc 0 betaChi, ∀ (S R : ℕ) (l : Observable → ℝ)
      (N : ℝ) (p : ℕ), 0 < p → 0 < R → 0 ≤ N → Reader β S l → Strong β p l R N →
      ∀ (I : Type) [Fintype I] [DecidableEq I] (z : I → Site) (r : I → ℕ) (F : I → Observable),
        Inside S R z r → (∀ i, Continuous (F i)) → (∀ i, DependsOn (F i) (box (r i) : Set Site)) →
        |l (fun σ => ∏ i, F i (moveSpin (z i) σ))| ≤
          N * ∏ i, C * high β p (F i) (r i) := by
  obtain ⟨C,hC,hp,_⟩ := Insertion.interiors Current.bounded_twist
  refine ⟨C,hC,?_⟩
  intro β hβ S R l N p hq hR hN hl hb I _ _ z r F hz hF hd
  have hr (i) : 0 < r i := (hz.clear i (mem_univ i)).1
  let G := Insertion.walls β r F univ
  have hG (i) : G i = gibbsAverage β (box (r i - 1)) (F i) := ite_eq_left (mem_univ i)
  have hc (i) : Continuous (G i) := walls_continuous (β := β) (r := r) hF univ i
  have hGd (i) : DependsOn (G i) (box (r i) : Set Site) :=
    walls_depends hr (fun i => .of_continuous (hF i)) hd i
  let X : Observable := fun σ => ∏ i, G i (moveSpin (z i) σ)
  have hX : Continuous X := continuous_finsetProd _ fun i _ => (hc i).comp (continuous_move _)
  have hXd : DependsOn X (box R : Set Site) := fun σ τ h => prod_congr rfl fun i _ =>
    hGd i fun u hu => h (z i + u) (mem_coe.mpr (hz.window i ((mem_move (z i) u).mpr hu)))
  rw [hl.walls hz.clear hz.update hF hd univ]
  refine (hb X hX hXd).trans (mul_le_mul_of_nonneg_left ?_ hN)
  have ha : Apart z r := fun i j hij =>
    lt_of_le_of_lt (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      ((hz.clear i (mem_univ i)).2 j hij)
  let H : I → Observable := fun i σ => G i σ ^ p
  have hh := hp β hβ R z r hr ha hz.large H (fun i => .of_continuous ((hc i).pow p))
    (fun i σ τ he => congrArg (· ^ p) (hGd i he))
  refine le_of_pow_le_pow_left₀ hq.ne'
    (prod_nonneg fun _ _ => mul_nonneg (zero_le_one.trans hC) (high_nonneg ..)) ?_
  refine (high_wall hq hR hX).trans ?_
  simp only [H,abs_pow] at hh
  simp only [X,abs_prod,← prod_pow,mul_pow]
  refine hh.trans (prod_le_prod₀ (fun i _ => mul_nonneg (zero_le_one.trans hC)
    (integral_nonneg fun _ => by positivity)) fun i _ => ?_)
  rw [hG,high_pow β hq]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC hq.ne') (integral_nonneg fun _ => by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Higher
end
