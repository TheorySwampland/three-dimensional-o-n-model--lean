module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Failure
import Mathlib.Tactic

/-! A single mixed negative moment is used for the whole family of
short paths. The number of possible families is independent of the
width. Only the common offset contributes a factor of s cubed. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density

open MeasureTheory Finset Typical
open Resistance.Spread (Family families mem_families net select)
open Cylinder.Sign (axis conduct)

variable {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T] {N : ℕ+}
    {p : Site →+ T} {β h c C W a A : ℝ} {μ : Measure (T → Spin N)}
    {s H k : ℕ} {X : Finset Site} {b : Fin 3}

omit [AddCommGroup T] in
private theorem small_net (R : Rate β c C W) (hC : 0 < C) (ht : RadiusTail μ C)
    (hk : 16384 ≤ k) (hf : Family H k b X) (hH : 20*H ≤ s) {v : Site}
    (hv : v ∈ cube s) (g : Site → T) :
    μ.real {σ | Sign.weight |axis σ| (net g H b v X) < Real.exp (-(R.Z*s*k/32))} ≤
      Real.exp (-(64*R.Z*s)) := by
  refine (ht _ _).trans (Real.exp_le_exp.mpr ?_)
  have hcard : ((net g H b v X).card:ℝ) ≤ k * (6*s:ℝ) := by
    exact_mod_cast hf.size (p := g) hH hv
  have h₁ := mul_le_mul_of_nonneg_right R.cost (show (0:ℝ) ≤ k*(s:ℝ) by positivity)
  have hz := one_pos.trans_le R.positive
  have h₂ := mul_le_mul_of_nonneg_left (show (16384:ℝ) ≤ k by exact_mod_cast hk)
    (show (0:ℝ) ≤ R.Z*s by positivity)
  linarith only [mul_le_mul_of_nonneg_left hcard hC.le,h₁,h₂]

theorem sparse [IsFiniteMeasure μ] (R : Rate β c C W)
    (hβ : 0 < β) (hh : 0 < h) (hu : h ≤ 1) (ha : 0 < a) (hC : 0 < C)
    (ht : RadiusTail μ C) (hk : 16384 ≤ k) (hk' : k^3 < H)
    (hs : 0 < s) (hH : 20*H ≤ s) (hp : Set.InjOn p (box (7*s) : Set Site))
    (he : Real.exp (-(R.τ*(↑(R.d*s):ℝ))) ≤ a/8)
    (hf : ∀ j, μ.real {σ | ¬ Block β p h a W R.τ (R.loss a k) (R.d*s) j σ} ≤ A)
    (i : T) :
    μ.real {σ | ¬ Geometry.Sparse H (fun u => conduct β p h σ (i+p u) (i+p u))
      (Real.exp (-(R.Z*s)))} ≤
      (box (5*H)).card * A +
        (families H k).card * ((s:ℝ)^3 * Real.exp (-(64*R.Z*s))) := by
  let E x := {σ : T → Spin N | ¬ Block β p h a W R.τ (R.loss a k) (R.d*s) (i+p x) σ}
  let F (q : Fin 3 × Finset Site) (v : Site) := {σ : T → Spin N |
    Sign.weight |axis σ| (net (fun u => i+p u) H q.1 v q.2) < Real.exp (-(R.Z*s*k/32))}
  have h₁ := finite_union (s := box (5*H)) (E := E) (fun x _ => hf (i+p x))
  have h₂ (q : Fin 3 × Finset Site) (hq : q ∈ families H k) :
      μ.real (⋃ v ∈ cube s, F q v) ≤ (s:ℝ)^3 * Real.exp (-(64*R.Z*s)) := by
    rw [← Nat.cast_pow,← cube_card]
    exact finite_union fun _ hv => small_net R hC ht hk (mem_families.mp hq) hH hv _
  refine (measureReal_mono (s₂ := (⋃ x ∈ box (5*H), E x) ∪
    ⋃ q ∈ families H k, ⋃ v ∈ cube s, F q v) ?_).trans
    ((measureReal_union_le _ _).trans (add_le_add h₁ (finite_union h₂)))
  intro σ hσ
  apply or_iff_not_imp_left.mpr
  intro hnone
  obtain ⟨b,X,hX,hbad⟩ := select hk' hσ
  have hb (x) (hx : x ∈ X) : Block β p h a W R.τ (R.loss a k) (R.d*s) (i+p x) σ :=
    of_not_not fun h' => hnone (Set.mem_iUnion₂.mpr ⟨x,hX.inside hx,h'⟩)
  obtain ⟨v,hv,hv'⟩ := bad R hβ hh hu ha (by omega) hX hs hH hp he i hb hbad
  exact Set.mem_iUnion₂.mpr ⟨(b,X),mem_families.mpr hX,Set.mem_iUnion₂.mpr ⟨v,hv,hv'⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density
