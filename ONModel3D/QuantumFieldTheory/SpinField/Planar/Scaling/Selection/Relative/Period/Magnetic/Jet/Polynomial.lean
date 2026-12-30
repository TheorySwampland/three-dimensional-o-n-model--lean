module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Germ
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Substitution.Expand

/-! At one cutoff, the same finite list of stationary arc coordinates
and the same scalar polynomials recover all entries of all tables.
The polynomials need no uniform estimates across cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ

open MvPowerSeries
open Reference.Substitution (Realizes mon realizes_mon)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read read_tail read_surjective residue_read)
open Separated (Coordinate coordinate_linearCombination finite_coordinates)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    (F : ι → MvPowerSeries ι ℝ) (M : ℕ)

def sample (g : (ι → ℝ) → ℝ) : Separated.Quotient F M :=
  Separated.project F M (read F M (formal g))

theorem sample_zero (hz : ∀ i, constantCoeff (F i) = 0) (g : (ι → ℝ) → ℝ) :
    Separated.residue hz (sample F M g) = g 0 := by
  rw [sample,Separated.residue_project,residue_read,constant]

theorem sample_const (c : ℝ) : sample F M (fun _ => c) =
    c • (1 : Separated.Quotient F M) := by
  have he : formal (fun _ : ι → ℝ => c) = c • (1 : MvPowerSeries ι ℝ) := by
    rw [(realized analyticAt_const).unique (Realizes.const c),c_eq_algebraMap,
      Algebra.smul_def,mul_one]
  rw [sample,he,map_smul,map_smul,map_one,map_one]

theorem sample_sum {J : Type} [Fintype J] {g : J → (ι → ℝ) → ℝ}
    (hg : ∀ j, AnalyticAt ℝ (g j) 0) :
    sample F M (fun x => ∑ j, g j x) = ∑ j, sample F M (g j) := by
  simp only [sample,formal_sum hg,map_sum]

theorem sample_mul {f g : (ι → ℝ) → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) :
    sample F M (fun x => f x * g x) = sample F M f * sample F M g := by
  rw [sample,formal_mul hf hg,map_mul,map_mul]
  rfl

theorem polynomial (q : Separated.Quotient F M) :
    ∃ g, AnalyticAt ℝ g (0 : ι → ℝ) ∧ sample F M g = q := by
  obtain ⟨a,rfl⟩ := Separated.project_surjective F M q
  obtain ⟨p,rfl⟩ := read_surjective F M a
  let g := fun x => ∑ d ∈ Jet.box ι M, coeff d p * mon d x
  have hg : AnalyticAt ℝ g 0 := Finset.analyticAt_fun_sum _ fun d _ =>
    analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ =>
      ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).analyticAt _).pow (d i))
  refine ⟨g,hg,congrArg (Separated.project F M) ?_⟩
  have he : formal g = ∑ d ∈ Jet.box ι M, C (coeff d p) * monomial d 1 :=
    (realized hg).unique (Realizes.sum _ fun d _ =>
      (Realizes.const _).mul (realizes_mon d))
  rw [he,map_sum,read_box _ (read_tail F M) p]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [monomial_eq',Finsupp.prod_fintype _ _ (fun _ => pow_zero _),map_one,one_mul,
    c_eq_algebraMap,map_mul,AlgHom.commutes,map_prod]
  simp only [map_pow]

theorem coordinates :
    ∃ k : ℕ, ∃ c : Fin k → Coordinate F M, ∃ g : Fin k → (ι → ℝ) → ℝ,
      (∀ i, AnalyticAt ℝ (g i) 0) ∧
      ∀ q, sample F M (fun x => ∑ i, g i x * (c i).read q) = q := by
  obtain ⟨k,c,L,hL⟩ := finite_coordinates F M
  obtain ⟨w,hw⟩ := coordinate_linearCombination hL (LinearMap.id (R := ℝ))
  choose g hg he using fun i => polynomial F M (w i)
  refine ⟨k,c,g,hg,fun q => ?_⟩
  refine (sample_sum F M (g := fun i x => g i x * (c i).read q)
    (fun i => (hg i).mul analyticAt_const)).trans (Eq.trans ?_ (hw q).symm)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sample_mul F M (hg i) analyticAt_const,he,sample_const,mul_smul_comm]
  exact congrArg ((c i).read q • ·) (mul_one (w i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Germ
end
