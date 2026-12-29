module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Initial.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Operator

/-! The entry bound for an initial table yields a uniform norm
estimate even at radii larger than one half. No relative radial order
between the moving and fixed points is imposed. -/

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

def cost (M : ℝ) (n : ℕ) := M^n * (2 * (((n+n:ℕ):ℝ) * (4*M)) + 1)^n

theorem cost_nonneg (hM : 1 ≤ M) (n : ℕ) : 0 ≤ cost M n := by
  have hm := zero_le_one.trans hM
  unfold cost
  positivity

variable {q : Fin n → Bool} {z : Config 2 n} {d : Fin n → ℝ}

theorem Small.norm (h : Small Δ M q z d) (hz : Good z) (p : Profile K Δ)
    (hM : 1 ≤ M) (hc : ∀ i j, edge Δ (inversion (z i)) (z j) ≤ M) :
    (∏ j, d j) * ‖signed K Δ ⟨n,q,z,hz⟩‖ ≤ (2 * (((n+n:ℕ):ℝ) * (4*M)) + 1)^n := by
  let a : Sheet := ⟨n,q,z,hz⟩
  have hi : Function.Injective (Fin.append (inversion ∘ z) z) :=
    (a.word (fun _ => 0)).joint_distinct (a.word (fun _ => 0))
  have hp : ∀ i, 0 ≤ reflected d i := by
    intro i
    rw [reflected]
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (h.pos i).le
    | right i => rw [Fin.append_right]; exact (h.pos i).le
  have hm := zero_le_one.trans hM
  have hr (i) : (∑ j, slot Δ (signs q) (Fin.append (inversion ∘ z) z) (reflected d) i j) ≤
      ((n+n:ℕ):ℝ) * (4*M) := by
    refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ => h.doubled hz hM hc i j)).trans_eq ?_
    rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have he := p.estimate hi hp (by positivity) hr
  have hw : (∏ i, reflected d i) = (∏ i, d i)^2 := by
    simp only [reflected,Fin.prod_univ_add,Fin.append_left,Fin.append_right,sq]
  rw [hw,pow_add] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← real_inner_self_eq_norm_sq,signed_gram p.geometry,
    sq ((2 * (((n+n:ℕ):ℝ) * (4*M)) + 1)^n)]
  exact he

theorem Small.cosine_bound (h : Small Δ M q z d) (hz : Good z) (p : Profile K Δ)
    (hR : Bounds Δ M R) (hs : ∀ i, z i ∈ R.all) :
    (∏ i, d i) * ‖cosine K Δ z q‖ ≤ cost M n := by
  let u : Sheet := ⟨n,q,z,hz⟩
  have ht := h.norm hz p hR.one (fun i j => hR.image _ (hs i) _ (hs j))
  have hw : 1 ≤ M^n * u.mass Δ := by
    have he := Finset.one_le_prod₀ (s := Finset.univ) (f := fun i => M * mass Δ (z i))
      (fun i _ => hR.lower _ (hs i))
    rw [Finset.prod_mul_distrib,Fin.prod_const] at he
    exact he
  have hv : ‖u.mass Δ • cosine K Δ z q‖ ≤ ‖signed K Δ u‖ := by
    rw [show u.mass Δ • cosine K Δ z q = u.value K Δ from (u.value_eq _ _).symm]
    exact WithLp.norm_fst_le _ (signed K Δ u)
  rw [norm_smul_of_nonneg (show 0 ≤ u.mass Δ from
    Finset.prod_nonneg fun i _ => mass_nonneg _ _)] at hv
  have hm := pow_nonneg (zero_le_one.trans hR.one) n
  have hd := (Finset.prod_pos (s := Finset.univ) fun i _ => h.pos i).le
  unfold cost
  calc
    _ ≤ (M^n * u.mass Δ) * ((∏ i, d i) * ‖cosine K Δ z q‖) :=
      le_mul_of_one_le_left (mul_nonneg hd (norm_nonneg _)) hw
    _ = M^n * ((∏ i, d i) * (u.mass Δ * ‖cosine K Δ z q‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv hd).trans ht) hm

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
