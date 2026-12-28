module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Reconstruction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Analytic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Kernel.Similar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Gap.Defect
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Symmetry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Initial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Radial.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Multiplier

/-! The dot-product unit of a thermal limit and the component unit of
the separated density differ by one positive scalar. Isotropy and
neutrality identify every entry of the matrix of pair readings. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Critical.Interaction Collision Filter MeasureTheory QFTInfra.Foundation
open FirstZero.Ball (RealWord Analytic Similar)
open Collision.Split (bump bump_at bump_concentrates)
open Length (Band)
open QFTInfra.WightmanAxiom
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {a z : ℕ → Spacing} {b : ℕ → Band}
  {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ}

theorem Realization.orthogonal (h : Realization S b a z P) (hS : IsRawField S) :
    OrthogonalLaw P :=
  orthogonal_of_tendsto h.field.1 fun j =>
    (Length.Return.Active.band (b j)).orthogonal_law hS (fun _ => z j) (a j)

namespace Reconstruction

variable {μ : FieldLaw 2} {f g : RealTest}

private theorem off_diagonal (h : FirstZero.RegularLaw μ) (ho : OrthogonalLaw μ) (hf : Window f) (hg : Window g) :
    (∫ ω, ω (componentTest 0 f) * ω (componentTest 1 g) ∂μ.toMeasure) = 0 := by
  let X (i j : Fin 2) (ω : Field 2) := ω (componentTest i f) * ω (componentTest j g)
  have hi (i j : Fin 2) : Integrable (X i j) μ.toMeasure :=
    h.products.pair _ _
  have hs : (∫ ω, X 1 0 ω ∂μ.toMeasure) = ∫ ω, X 0 1 ω ∂μ.toMeasure := by
    simpa only [X, Equiv.swap_apply_left, Equiv.swap_apply_right] using
      Collision.permuted_pair ho (Equiv.swap 0 1) 0 1 f g
  have hz : (∫ ω, magnetic ω f * magnetic ω g ∂μ.toMeasure) = 0 := by
    simpa only [FirstZero.table, moment, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      map_one, mul_one] using
      h.stable.symmetric.neutral [⟨f,hf⟩,⟨g,hg⟩] [] (by simp)
  have hw : Integrable (fun ω => magnetic ω f * magnetic ω g) μ.toMeasure := by
    simpa only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, map_one, mul_one] using
      integrable_word h.products [f,g] []
  have he (ω : Field 2) : (magnetic ω f * magnetic ω g).im = X 0 1 ω + X 1 0 ω := by
    simp [magnetic, X]
    rfl
  have ht := integral_im hw
  simp only [RCLike.im_to_complex, he, hz, Complex.zero_im] at ht
  rw [integral_add (hi 0 1) (hi 1 0), hs] at ht
  exact add_self_eq_zero.mp ht

theorem component_pair (h : FirstZero.RegularLaw μ) (ho : OrthogonalLaw μ)
    (i j : Fin 2) (hf : Window f) (hg : Window g) :
    RealWord (μ.map (fun ω => Real.sqrt 2 • ω)) ![i,j] ![f,g] =
      if i = j then RealWord (μ.map (fun ω => Real.sqrt 2 • ω)) ![0,0] ![f,g] else 0 := by
  simp only [RealWord,mixedMoment_map_smul]
  simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hij : i = j
  · subst j
    have he := Collision.permuted_pair ho (Equiv.swap 0 i) 0 0 f g
    rw [Equiv.swap_apply_left] at he
    rw [he,ite_eq_left rfl]
  rw [ite_eq_right hij]
  have hz := off_diagonal h ho hf hg
  rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact mul_eq_zero_of_right _ hz
  have he := Collision.permuted_pair ho (Equiv.swap 0 1) 0 1 f g
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at he
  exact mul_eq_zero_of_right _ (he.trans hz)

theorem kernel_pair (h : FirstZero.RegularLaw μ) (ho : OrthogonalLaw μ)
    (hm : RepresentsMoments (μ.map (fun ω => Real.sqrt 2 • ω)) M)
    (hk : RepresentsSeparated M K) (i j : Fin 2) {x y : Point 2} (hxy : x ≠ y) :
    K 2 ![i,j] ![x,y] = if i = j then K 2 ![0,0] ![x,y] else 0 := by
  have hi : Function.Injective (![x,y] : Config 2 2) := Matrix.injective_pair_iff_ne.mpr hxy
  have hl (p q : Fin 2) := FirstZero.Ball.word_limit hm hk ![p,q] hi
    (F := fun n => ![bump x n,bump y n]) Critical.Rotation.radius_tendsto (by
      intro n k
      fin_cases k <;> exact bump_at _ _)
  have he (n : ℕ) := component_pair h ho i j
    ((bump_concentrates x).window n) ((bump_concentrates y).window n)
  by_cases hij : i = j
  · rw [ite_eq_left hij]
    exact tendsto_nhds_unique_of_eventuallyEq (hl i j) (hl 0 0)
      (Eventually.of_forall fun n => (he n).trans (ite_eq_left hij))
  rw [ite_eq_right hij]
  exact tendsto_nhds_unique_of_eventuallyEq (hl i j) tendsto_const_nhds
    (Eventually.of_forall fun n => (he n).trans (ite_eq_right hij))

end Reconstruction

theorem Realization.component (h : Realization S b a z P) (hS : IsRawField S)
    (hs : Scales P Δ) :
    ∃ (M : MomentFamily 2) (W : JointDistribution 2 (Fin 2)) (K : Kernel 2),
      Reconstructs (P.map (fun ω => Real.sqrt 2 • ω)) M W ∧ RepresentsSeparated M K ∧
      Analytic K ∧ Similar K Δ := by
  let c : Spacing := ⟨Real.sqrt 2, Real.sqrt_pos.mpr zero_lt_two⟩
  obtain ⟨M,W,hr⟩ := h.reconstructs hS
  have hR := reconstructs_smul hr c
  obtain ⟨K,hk,ha⟩ := FirstZero.Ball.exists_analytic hR
  exact ⟨_,_,K,hR,hk,ha,FirstZero.Ball.similar hR hk (Collision.scales_adjust hs c)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
