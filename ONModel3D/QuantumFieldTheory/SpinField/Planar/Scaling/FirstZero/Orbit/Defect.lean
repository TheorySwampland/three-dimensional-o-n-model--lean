module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Defect.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Strict
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Defect.Strict.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry

/-! Expand the real cumulant using only neutrality on the regular
table and internal symmetry on the sample's tail. With three equal
arguments all three defects agree, and Cauchy–Schwarz transfers
strictness to the fourth moment with two copies of each window. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter NonGaussian MeasureTheory
open Harmonic.Magnetic (mesh)
open Return (Tail)
open Collision renaming reading → realWord

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail} {f g u v : RealTest}

private theorem real_four (hm : RegularLaw μ) (f g u v : Label) :
    8 * (∫ ω, ω (componentTest 0 f.val) * ω (componentTest 0 g.val) *
      ω (componentTest 0 u.val) * ω (componentTest 0 v.val) ∂μ.toMeasure) =
      (table μ [f,g] [u,v]).re + (table μ [f,u] [g,v]).re +
      (table μ [f,v] [g,u]).re := by
  let P : Fin 8 → List Label :=
    ![[f,g], [f,u], [f,v], [f,g,u,v], [f,g,u], [f,g,v], [f,u,v], [f]]
  let N : Fin 8 → List Label := ![[u,v], [g,v], [g,u], [], [v], [u], [g], [g,u,v]]
  let F (i : Fin 8) := realWord ((P i).map Subtype.val) ((N i).map Subtype.val)
  have hi (i) : Integrable (F i) μ.toMeasure :=
    (integrable_word hm.products _ _).re
  have he (i) : (∫ ω, F i ω ∂μ.toMeasure) = (table μ (P i) (N i)).re :=
    reading_integral hm.products _ _
  have hp (ω : Field 2) :
      8 * (ω (componentTest 0 f.val) * ω (componentTest 0 g.val) *
        ω (componentTest 0 u.val) * ω (componentTest 0 v.val)) = ∑ i, F i ω := by
    have hh (a : RealTest) : (magnetic ω a).re = ω (componentTest 0 a) := by simp [magnetic]
    rw [Fin.sum_univ_eight]
    change _ = realWord [f,g] [u,v] ω + realWord [f,u] [g,v] ω + realWord [f,v] [g,u] ω +
      realWord [f,g,u,v] [] ω + realWord [f,g,u] [v] ω + realWord [f,g,v] [u] ω +
      realWord [f,u,v] [g] ω + realWord [f] [g,u,v] ω
    simpa only [realWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
      mul_one,map_one,mul_assoc,hh] using
      product_re (magnetic ω f.val) (magnetic ω g.val) (magnetic ω u.val) (magnetic ω v.val)
  have hz (i : Fin 8) (hi : 3 ≤ i.val) : table μ (P i) (N i) = 0 := by
    apply hm.stable.symmetric.neutral
    fin_cases i <;> simp [P,N] at hi ⊢
  rw [← integral_const_mul]
  simp only [hp]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [he,Fin.sum_univ_eight,hz 3 (by decide),hz 4 (by decide),hz 5 (by decide),
    hz 6 (by decide),hz 7 (by decide),Complex.zero_re,add_zero]
  rfl

theorem Snapshot.cumulant_defect (h : Snapshot ν S z μ U) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) :
    -8 * fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) ![f,g,u,v] =
      defect μ f g u v + defect μ f u g v + defect μ f v g u := by
  have ho := orthogonal_of_tendsto h.limit.1 fun j => orthogonal_law h.free h.raw z (mesh j)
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

theorem Sample.cumulant_defect (h : Sample ν S z μ Δ U) (hf : Window f) (hg : Window g)
    (hu : Window u) (hv : Window v) :
    -8 * fourthCumulant μ (EuclideanSpace.single (0 : Fin 2) 1) ![f,g,u,v] =
      defect μ f g u v + defect μ f u g v + defect μ f v g u :=
  h.snapshot.cumulant_defect hf hg hu hv

theorem Sample.defect_double_strict (h : Sample ν S z μ Δ U)
    (hk : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
      fourthCumulant μ e f < 0)
    (hf : Window f) (hf' : f ≠ 0) (hg : Window g) (hg' : g ≠ 0) : 0 < defect μ f f g g :=
  h.snapshot.defect_double_strict hk hf hf' hg hg'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
