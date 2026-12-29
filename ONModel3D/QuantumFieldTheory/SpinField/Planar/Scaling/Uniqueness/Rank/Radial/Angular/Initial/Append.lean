module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Mixed.Definition

/-! A fixed word contributes only separated edges. Appending it
does not change the price of any potentially short pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

namespace Initial

variable {a : Sheet} {R : Region a} {M : ℝ}

variable {q : Fin n → Bool} {z : Config 2 n} {d : Fin n → ℝ}

theorem Small.append (h : Small Δ M q z d)
    (hR : Bounds Δ M R) (hs : ∀ i, z i ∈ R.left ∪ R.right) :
    Small Δ M (Fin.append q a.q) (Fin.append z a.z)
      (Fin.append d (fun _ : Fin a.n => 1)) := by
  let w := Fin.append d (fun _ : Fin a.n => (1:ℝ))
  have hm : M ≤ 4*M := by linarith only [hR.one]
  have hw (i) : 0 < w i ∧ w i ≤ 1 := by
    unfold w
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ⟨h.pos i,h.le i⟩
    | right i => rw [Fin.append_right]; exact ⟨one_pos,le_rfl⟩
  refine ⟨fun i => (hw i).1,fun i => (hw i).2,fun i j => ?_⟩
  have hh (u v : Point 2) (he : edge Δ u v ≤ M) :
      w i * w j * edge Δ u v ≤ 4*M :=
    (mul_le_of_le_one_left (edge_nonneg ..)
      ((mul_le_of_le_one_left (hw j).1.le (hw i).2).trans (hw j).2)).trans (he.trans hm)
  have h1 := slot_le (fun i => (hw i).1.le) Δ (Fin.append q a.q) (Fin.append z a.z) i j
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [slot,Fin.append_left]
      exact h.bound i j
    | right j =>
      refine h1.trans ?_
      rw [Fin.append_left,Fin.append_right]
      exact hh _ _ (hR.mixed _ (hs i) j)
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      refine h1.trans ?_
      rw [Fin.append_left,Fin.append_right,edge_comm]
      exact hh _ _ (hR.mixed _ (hs j) i)
    | right j =>
      by_cases hij : i = j
      · subst j
        simp only [slot,ite_true]
        exact (zero_le_one.trans hR.one).trans hm
      refine h1.trans ?_
      simp only [Fin.append_right]
      exact hh _ _ (hR.fixed i j hij)

theorem Small.raw (h : Small Δ M q z d)
    (hz : Good (Fin.append z a.z)) (p : Profile K Δ)
    (hR : Bounds Δ M R) (hs : ∀ i, z i ∈ R.left ∪ R.right) :
    (∏ j, d j) * ‖cosine K Δ (Fin.append z a.z) (Fin.append q a.q)‖ ≤ cost M (n+a.n) := by
  have hq (i) : Fin.append z a.z i ∈ R.all := by
    cases i using Fin.addCases with
    | left j => rw [Fin.append_left]; exact Or.inl (hs j)
    | right j => rw [Fin.append_right]; exact Or.inr (Set.mem_range_self j)
  have hu := (h.append hR hs).cosine_bound hz p hR hq
  simpa only [Fin.prod_univ_add,Fin.append_left,Fin.append_right,Finset.prod_const_one,mul_one]
    using hu

theorem Small.join_bound (h : Small Δ M q z d)
    (hz : Good (Fin.append z a.z)) (p : Profile K Δ)
    (hR : Bounds Δ M R) (hs : ∀ i, z i ∈ R.left ∪ R.right) :
    (∏ j, d j) * ‖join K Δ q a.q z a.z‖ ≤ cost M (n+a.n) := by
  have hd := (Finset.prod_pos (s := Finset.univ) fun i _ => h.pos i).le
  rw [join,norm_smul_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),mul_left_comm]
  have hl := mul_le_mul_of_nonneg_left (norm_add_le
    (cosine K Δ (Fin.append z a.z) (Fin.append q a.q))
    (cosine K Δ (Fin.append z a.z) (Fin.append (fun i => !(q i)) a.q))) hd
  rw [mul_add] at hl
  linarith only [hl,h.raw hz p hR hs,h.flip.raw hz p hR hs]

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
