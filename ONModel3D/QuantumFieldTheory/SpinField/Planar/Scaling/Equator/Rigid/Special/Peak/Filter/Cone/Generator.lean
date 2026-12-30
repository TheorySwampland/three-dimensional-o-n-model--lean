module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Factor
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Linear representatives of the infinitesimal heat operators. Only
their values on the strong derivative domains enter the identities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone

open Filter Set
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B C : ℝ → H →L[ℂ] H} {x y z v : H}

def domain (A : ℝ → H →L[ℂ] H) : Submodule ℂ H where
  carrier := {x | ∃ y, Rate A x y}
  zero_mem' := ⟨_,Rate.origin A⟩
  add_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨_,hu.sum hv⟩
  smul_mem' := by
    rintro c x ⟨u,hu⟩
    exact ⟨_,hu.multiply c⟩

theorem exists_generator (A : ℝ → H →L[ℂ] H) :
    ∃ X : Module.End ℂ H, ∀ x ∈ domain A, Rate A x (-(X x)) := by
  choose f hf using (fun x : domain A => (show ∃ y, Rate A x y from x.property))
  let U : domain A →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun x y => (hf (x+y)).unique ((hf x).sum (hf y))
      map_smul' := fun c x => (hf (c • x)).unique ((hf x).multiply c) }
  obtain ⟨g,hg⟩ := U.exists_extend
  refine ⟨-g,fun x hx => ?_⟩
  have he : g x = f ⟨x,hx⟩ := DFunLike.congr_fun hg ⟨x,hx⟩
  rw [LinearMap.neg_apply,neg_neg,he]
  exact hf ⟨x,hx⟩

/-- The sign convention is that a heat is the exponential of minus the generator. -/
def generator (A : ℝ → H →L[ℂ] H) : Module.End ℂ H := (exists_generator A).choose

theorem rate_generator (hx : x ∈ domain A) : Rate A x (-(generator A x)) :=
  (exists_generator A).choose_spec x hx

theorem Rate.mem (h : Rate A x y) : x ∈ domain A := ⟨y,h⟩

theorem Rate.generator_eq (h : Rate A x y) : generator A x = -y := by
  rw [h.unique (rate_generator h.mem),neg_neg]

theorem Branch.pair (h : Branch A) (hx : x ∈ domain A) (hy : y ∈ domain A) :
    ⟪x,generator A y⟫_ℂ = ⟪generator A x,y⟫_ℂ := by
  simpa only [inner_neg_left,inner_neg_right,neg_inj] using
    (rate_generator hx).symmetric (rate_generator hy) h.symmetric

theorem Branch.exchange (ha : Branch A) (hb : Branch B)
    (hc : ∀ t > (0:ℝ), ∀ s > (0:ℝ), ∀ x, A t (B s x) = B s (A t x))
    (hxa : x ∈ domain A) (hxb : x ∈ domain B) (hya : y ∈ domain A) (hyb : y ∈ domain B) :
    ⟪generator A x,generator B y⟫_ℂ = ⟪generator B x,generator A y⟫_ℂ := by
  simpa only [inner_neg_left,inner_neg_right,neg_neg] using
    (Rate.swap (rate_generator hxa) (rate_generator hya) (rate_generator hxb)
      (rate_generator hyb) ha.symmetric hb.symmetric (fun _ ht _ hs => hc _ ht _ hs x))

variable [CompleteSpace H]

theorem Split.first_domain (h : Split C A B) (hx : x ∈ domain C) : x ∈ domain A :=
  h.rate (rate_generator hx)

theorem Split.second_domain (h : Split C A B) (hx : x ∈ domain C) : x ∈ domain B :=
  h.swap.first_domain hx

theorem Split.generator_eq (h : Split C A B) (hx : x ∈ domain C) :
    generator C x = generator A x + generator B x := by
  have he := (h.total (rate_generator (h.first_domain hx))
    (rate_generator (h.second_domain hx))).generator_eq
  rw [he,neg_add_rev,neg_neg,neg_neg,add_comm]

omit [CompleteSpace H] in
theorem Rate.rescale (h : Rate A x y) {a : ℝ} (ha : 0 < a) :
    Rate (fun t => A (a*t)) x (a • y) := by
  refine h.change (f := fun t => a*t) ?_ ?_
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero] using ht.const_mul a
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos ha ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (mul_div_cancel_right₀ _ (show 0 < t from ht).ne').symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Cone
end
