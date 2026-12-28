module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Defect

/-! The orthogonal action on each free row survives the chosen tail.
Neutrality then expresses the fourth cumulant as three defects, and
the signed estimate transfers strictness to two opposite pairs. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Critical.Interaction Collision Filter NonGaussian MeasureTheory
open Harmonic.Magnetic (mesh)
open FirstZero.Return (Tail)
open FirstZero.Orbit (real_four)
open scoped InnerProductSpace

variable {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {U : Tail} {f g u v : RealTest}

theorem Active.orthogonal_law {ν : State} (hν : Active ν) (hS : IsRawField S)
    (z : UnitFn) (a : Spacing) : OrthogonalLaw (law ν S z a) := by
  intro U
  let R : SpinTest 2 →L[ℝ] SpinTest 2 :=
    SchwartzMap.postcompCLM U.toContinuousLinearEquiv.toContinuousLinearMap
  let T (σ : SpinConfiguration 2) := (z a).val • S a σ
  have hF := (lattice_scaled hS z) a
  have hR : Continuous (fun ω : Field 2 => ω.comp R) := (R.precomp ℝ).continuous
  have hU := hν.regular.symmetric U.symm
  have he : (fun ω : Field 2 => ω.comp R) ∘ T = T ∘ rotate U.symm := by
    funext σ
    apply ContinuousLinearMap.ext
    intro f
    apply ((hF.2 σ (R f)).congr_fun _).unique (hF.2 (rotate U.symm σ) f)
    intro x
    have hr (p) : R f p = U (f p) := rfl
    rw [hr, U.inner_map_eq_flip]
    rfl
  change (ν.map T).map (fun ω => ω.comp R) = ν.map T
  apply ProbabilityMeasure.toMeasure_injective
  have hm : Measurable T := hF.1
  simp only [ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map hR.measurable hm, he, ← Measure.map_map hm hU.measurable, hU.map_eq]

variable {ν : Path}

theorem Snapshot.cumulant_defect (h : Snapshot ν S z μ U) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) :
    -8 * fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) ![f,g,u,v] =
      defect μ f g u v + defect μ f u g v + defect μ f v g u := by
  have ho := orthogonal_of_tendsto h.limit.1 fun j => (h.free j).orthogonal_law h.raw z (mesh j)
  have hp (x y : RealTest) : (moment μ [x] [y]).re = 2 * windowPair μ 0 x y := by
    rw [moment_singleton, magnetic_pair_of_orthogonal ho h.regular.products, Complex.ofReal_re]
    rfl
  have he : 8 * (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) *
      ω (componentTest 0 u) * ω (componentTest 0 v) ∂μ.toMeasure) =
      (moment μ [f,g] [u,v]).re + (moment μ [f,u] [g,v]).re +
      (moment μ [f,v] [g,u]).re :=
    real_four h.regular ⟨f,hf⟩ ⟨g,hg⟩ ⟨u,hu⟩ ⟨v,hv⟩
  rw [defect, defect, defect, moment_re_comm μ [u] [g], moment_re_comm μ [v] [g],
    moment_re_comm μ [v] [u]]
  simp only [hp, fourthCumulant, wickSum, Fin.prod_univ_four]
  change -8 * ((∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) *
      ω (componentTest 0 u) * ω (componentTest 0 v) ∂μ.toMeasure) -
    (windowPair μ 0 f g * windowPair μ 0 u v + windowPair μ 0 f u * windowPair μ 0 g v +
      windowPair μ 0 f v * windowPair μ 0 g u)) = _
  rw [neg_mul, mul_sub, he]
  ring

theorem Snapshot.defect_double_strict (h : Snapshot ν S z μ U)
    (hk : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant μ e f < 0)
    (hf : Window f) (hf' : f ≠ 0) (hg : Window g) (hg' : g ≠ 0) : 0 < defect μ f f g g := by
  have he : ‖(EuclideanSpace.single (0 : Fin 2) 1 : SpinSpace 2)‖ = 1 :=
    (PiLp.norm_single 2 (β := fun _ : Fin 2 => ℝ) 0 1).trans norm_one
  have hq : IsQuartet ![f,f,f,g] := by
    intro i
    fin_cases i
    · exact ⟨hf',hf.2⟩
    · exact ⟨hf',hf.2⟩
    · exact ⟨hf',hf.2⟩
    · exact ⟨hg',hg.2⟩
  have hc := h.cumulant_defect hf hf hf hg
  rw [defect_swap μ f g f f] at hc
  have hd : 0 < defect μ f f f g := by linarith only [hc,hk _ he _ hq]
  rw [defect_swap μ f f f g] at hd
  rw [defect_swap μ f f g g]
  exact pos_of_mul_pos_right ((sq_pos_of_pos hd).trans_le
    (h.defect_sq_le hf.1 hg.1 hf hf)) (h.regular.defect_nonneg hf hf hf hf)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
