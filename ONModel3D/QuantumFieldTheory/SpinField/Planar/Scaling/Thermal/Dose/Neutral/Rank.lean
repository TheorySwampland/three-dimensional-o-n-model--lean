module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.SpecialFunctions.Exp
import MaximalCorrelation.Covariance

/-! Real neutral cones. Three commuting half-turns suffice to locate
a supporting pair in a common fixed space. Projection onto the closed
cone avoids a choice of boundary chart or a Haar average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : ProperCone ℝ E} {x y z s : E}

def Dual (C : ProperCone ℝ E) (x : E) : Prop := ∀ y ∈ C, 0 ≤ ⟪x,y⟫_ℝ

def Acute (C : ProperCone ℝ E) : Prop := ∀ x ∈ C, Dual C x

/-- The linear coefficient of a cone-preserving quadratic vanishes
on every supporting pair. Both signs of the parameter are used. -/
theorem Dual.linear (hx : Dual C x) (h : ⟪x,y⟫_ℝ = 0)
    (hp : ∃ w : E, ∀ t : ℝ, y + t • z + (t*t) • w ∈ C) : ⟪x,z⟫_ℝ = 0 := by
  obtain ⟨w,hw⟩ := hp
  have hh : (⟪x,z⟫_ℝ/2)^2 ≤ ⟪x,w⟫_ℝ * 0 := by
    apply QFTInfra.LatticeMaximalCorrelation.sq_le_of_quadratic
    intro t
    have hi := hx _ (hw t)
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right,h] at hi
    linarith only [hi]
  rw [mul_zero] at hh
  exact (div_eq_zero_iff.mp (sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _)))).resolve_right
    two_ne_zero

/-- Half-turns around three orthogonal axes. -/
structure Turns (C : ProperCone ℝ E) where
  move : Fin 3 → E ≃ₗᵢ[ℝ] E
  twice : ∀ i x, move i (move i x) = x
  compose : ∀ x, move 2 x = move 0 (move 1 x)
  preserve : ∀ i x, x ∈ C → move i x ∈ C

namespace Turns

variable (R : Turns C)

theorem fixed (hz : z ≠ 0) (h : ⟪z,s⟫_ℝ = 0) (hs : ∀ i, R.move i s = s) :
    ∃ (i : Fin 3) (u : E), u ≠ 0 ∧ ⟪u,s⟫_ℝ = 0 ∧ R.move i u = u := by
  have aux (i : Fin 3) :
      ⟪z + R.move i z,s⟫_ℝ = 0 ∧ R.move i (z + R.move i z) = z + R.move i z := by
    have hh : ⟪R.move i z,s⟫_ℝ = 0 := by
      rw [← hs i,(R.move i).inner_map_map,h]
    exact ⟨by rw [inner_add_left,h,hh,add_zero],by rw [map_add,R.twice,add_comm]⟩
  by_cases h₀ : z + R.move 0 z = 0
  · by_cases h₁ : z + R.move 1 z = 0
    · refine ⟨2,z,hz,h,?_⟩
      rw [R.compose,eq_neg_of_add_eq_zero_right h₁,map_neg,eq_neg_of_add_eq_zero_right h₀,neg_neg]
    exact ⟨1,_,h₁,aux 1⟩
  exact ⟨0,_,h₀,aux 0⟩

theorem outside (hc : Acute C) (hz : z ≠ 0) (h : ⟪z,s⟫_ℝ = 0)
    (hs : ∀ i, R.move i s = s) :
    ∃ (i : Fin 3) (u : E), u ∉ C ∧ ⟪u,s⟫_ℝ = 0 ∧ R.move i u = u := by
  obtain ⟨i,u,hu,he,hf⟩ := R.fixed hz h hs
  by_cases hg : u ∈ C
  · refine ⟨i,-u,?_,by rw [inner_neg_left,he,neg_zero],by rw [map_neg,hf]⟩
    intro hn
    have hh := hc _ hg _ hn
    rw [inner_neg_right,real_inner_self_eq_norm_sq,neg_nonneg] at hh
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu)).not_ge hh
  exact ⟨i,u,hg,he,hf⟩

variable [FiniteDimensional ℝ E]

/-- The normal y-u at the cone projection y is dual and is
orthogonal to y. Projection preserves the chosen half-turn. -/
theorem supporting {i : Fin 3} {u : E} (hu : u ∉ C) (hf : R.move i u = u) :
    ∃ y ∈ C, R.move i y = y ∧ Dual C (y-u) ∧ ⟪y-u,y⟫_ℝ = 0 ∧ y-u ≠ 0 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  obtain ⟨y,hy,he⟩ := exists_norm_eq_iInf_of_complete_convex C.nonempty
    C.isClosed.isComplete C.convex u
  have hp := (norm_eq_iInf_iff_real_inner_le_zero C.convex hy).mp he
  have hd : Dual C (y-u) := by
    intro z hz
    have h := hp (z+y) (C.add_mem hz hy)
    rw [add_sub_cancel_right] at h
    rwa [← neg_sub,inner_neg_left,neg_nonneg]
  refine ⟨y,hy,?_,hd,?_,fun h => hu (sub_eq_zero.mp h ▸ hy)⟩
  · have hi := hp (R.move i y) (R.preserve i y hy)
    have he₁ : ⟪u,R.move i y⟫_ℝ = ⟪u,y⟫_ℝ := by
      simpa only [hf] using (R.move i).inner_map_map u y
    rw [inner_sub_left,inner_sub_right,he₁,inner_sub_right] at hi
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    refine le_antisymm ?_ real_inner_self_nonneg
    rw [inner_sub_left,inner_sub_right,inner_sub_right,(R.move i).inner_map_map]
    linarith only [hi,real_inner_comm y (R.move i y)]
  · have h := hp 0 C.zero_mem
    rw [zero_sub,inner_neg_right] at h
    refine le_antisymm ?_ (hd y hy)
    rwa [← neg_sub,inner_neg_left]

/-- A common dipole detected by every nonzero dual vector suffices.
The remaining test is only on a pair fixed by the same half-turn. -/
theorem rank (hc : Acute C) (hs : ∀ i, R.move i s = s)
    (hu : ∀ x, Dual C x → x ≠ 0 → ⟪x,s⟫_ℝ ≠ 0)
    (ht : ∀ i x y, Dual C x → y ∈ C → ⟪x,y⟫_ℝ = 0 →
      R.move i x = x → R.move i y = y → ⟪x,s⟫_ℝ * ⟪y,s⟫_ℝ = 0) :
    Module.finrank ℝ E ≤ 1 := by
  apply finrank_le_one_iff.mpr
  refine ⟨s,(Submodule.span_singleton_eq_top_iff ℝ s).mp ?_⟩
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine eq_bot_iff.mpr fun z hz => ?_
  rw [Submodule.mem_bot]
  by_contra hn
  have h₁ := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hz
  obtain ⟨i,u,hu',he,hf⟩ := R.outside hc hn h₁ hs
  obtain ⟨y,hy,hy',hx,hxy,hx'⟩ := R.supporting hu' hf
  have h₂ := hu _ hx hx'
  have hy0 : y ≠ 0 := by
    intro h
    exact h₂ (by rw [h,zero_sub,inner_neg_left,he,neg_zero])
  exact (mul_ne_zero h₂ (hu _ (hc _ hy) hy0))
    (ht i _ y hx hy hxy (by rw [map_sub,hy',hf]) hy')

end Turns

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end

/-! Nonzero dual states are seen by the two-leg word. The
synchronous quadratic inserts a neutral word into a dipole. Its
linear term contains both choices of the relative signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open scoped InnerProductSpace InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : ProperCone ℝ E} {x y s : E}

/-- The labels at index k have k+1 positive and k+1 negative
magnetic legs. Only words with nonvanishing vacuum factors are
needed as long as their projections span the first band. -/
structure Words (C : ProperCone ℝ E) (s : E) where
  Index : ℕ → Type
  state : ∀ k, Index k → E
  nonnegative : ∀ k i, state k i ∈ C
  dipole : ∀ i, ∃ a : ℝ, state 0 i = a • s
  total : Submodule.span ℝ {x | ∃ k i, state k i = x} = ⊤
  insertion : ∀ k (i : Index (k+1)),
    ∃ (q : Index 0) (p : Index k) (a b : ℝ) (z w : E), a ≠ 0 ∧ z ∈ C ∧
      ∀ t : ℝ, state 0 q + t • (a • (state (k+1) i + z) - b • state k p)
        + (t*t) • w ∈ C

theorem Words.visible (W : Words C s) (hx : Dual C x) (hn : x ≠ 0) :
    ⟪x,s⟫_ℝ ≠ 0 := by
  intro he
  have hd (i) : ⟪x,W.state 0 i⟫_ℝ = 0 := by
    obtain ⟨a,ha⟩ := W.dipole i
    rw [ha,real_inner_smul_right,he,mul_zero]
  have hz (k : ℕ) (i : W.Index k) : ⟪x,W.state k i⟫_ℝ = 0 := by
    induction k with
    | zero => exact hd _
    | succ k ih =>
      obtain ⟨q,p,a,b,z,w,ha,hz,hq⟩ := W.insertion k i
      have hh := hx.linear (hd q) ⟨w,hq⟩
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,ih p,mul_zero,sub_zero,
        inner_add_right] at hh
      have ht := (mul_eq_zero.mp hh).resolve_left ha
      exact le_antisymm (by linarith only [ht,hx z hz]) (hx _ (W.nonnegative _ _))
  have h : Submodule.span ℝ {v | ∃ k i, W.state k i = v} ≤ (ℝ ∙ x)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,i,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hz k i)
  rw [W.total] at h
  exact hn (inner_self_eq_zero.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h (show x ∈ (⊤ : Submodule ℝ E) by simp))))

theorem Words.dipole_ne [Nontrivial E] (W : Words C s) (ha : Acute C) : s ≠ 0 := by
  intro he
  have h : Submodule.span ℝ {x | ∃ k i, W.state k i = x} ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,i,rfl⟩
    change W.state k i ∈ (⊥ : Submodule ℝ E)
    rw [Submodule.mem_bot]
    by_contra hn
    exact W.visible (ha _ (W.nonnegative k i)) hn ((congrArg (fun y => ⟪W.state k i,y⟫_ℝ) he).trans (inner_zero_right _))
  rw [W.total] at h
  exact bot_ne_top (top_unique h)

/-- Enough generators to test the dual cone. -/
structure Generates (C : ProperCone ℝ E) (S : Set E) : Prop where
  inside : S ⊆ C
  test : ∀ x, (∀ y ∈ S, 0 ≤ ⟪x,y⟫_ℝ) → Dual C x

variable {S : Set E}

theorem Generates.acute (h : Generates C S)
    (hh : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ ⟪x,y⟫_ℝ) : Acute C := by
  intro x hx
  apply h.test
  intro y hy
  rw [real_inner_comm]
  exact h.test y (hh y hy) x hx

theorem Generates.expand [CompleteSpace E] (h : Generates C S)
    (T : E →L[ℝ] E) (ht : ∀ z ∈ S, T z ∈ C) (hy : y ∈ C) :
    T y ∈ C := by
  by_contra hn
  obtain ⟨w,hw,hl⟩ := C.hyperplane_separation' hn
  have hp : Dual C ((T†) w) := by
    apply h.test
    intro z hz
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm]
    exact hw _ (ht z hz)
  have he := hp _ hy
  rw [ContinuousLinearMap.adjoint_inner_left,real_inner_comm] at he
  exact hl.not_ge he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end

/-! Read a single charge-one leg from two opposite directions in
the plane perpendicular to a half-turn. Scalar contributions agree
in the two directions. Taking the odd part of the determinant
removes them without diagonalizing the scalar multiplicity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Filter
open scoped InnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : ProperCone ℝ E} {S : Set E} {R : Turns C} {x y s : E} {d Δ : ℝ}

/-- The missing endpoint denotes the vacuum. -/
abbrev MatrixElement (E : Type*) := Option E → Option E → ℝ

def wedge (F : MatrixElement E) (x y : E) : ℝ :=
  F (some x) (some y) * F none none - F (some x) none * F none (some y)

def mixed (F G : MatrixElement E) (x y : E) : ℝ :=
  F (some x) (some y) * G none none + G (some x) (some y) * F none none -
  F (some x) none * G none (some y) - G (some x) none * F none (some y)

def even (F G : MatrixElement E) (a : ℝ) : MatrixElement E :=
  fun x y => a * ((F x y + G x y) / 2)

def odd (F G : MatrixElement E) (b : ℝ) : MatrixElement E :=
  fun x y => b * ((F x y - G x y) / 2)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem mixed_eq (F G : MatrixElement E) (a b : ℝ) (x y : E) :
    mixed (even F G a) (odd F G b) x y =
      a * b / 2 * (wedge F x y - wedge G x y) := by
  unfold mixed even odd wedge
  ring

def ground (s : E) : Option E → ℝ
  | none => 1
  | some x => ⟪x,s⟫_ℝ

def derivative (s : E) (Δ d : ℝ) : Option E → ℝ
  | none => 2 * Δ
  | some x => (2 * Δ - d) * ⟪x,s⟫_ℝ

def Turns.fixes (R : Turns C) (i : Fin 3) : Option E → Prop
  | none => True
  | some x => R.move i x = x

/-- Even and odd charge-one matrix elements at the first two angular
orders. The odd test is multiplied by the squared norm of the first
translation descendant. The last field concerns only generators of
the neutral cone. -/
structure Axis (R : Turns C) (S : Set E) (s : E) (Δ d : ℝ) where
  entry : Fin 3 → ℕ → Bool → MatrixElement E
  value : ∀ i v w, R.fixes i v → R.fixes i w →
    Tendsto (fun k => even (entry i k true) (entry i k false)
      (Real.exp (k*Δ)) v w) atTop (𝓝 (ground s v * ground s w))
  slope : ∀ i v w, R.fixes i v → R.fixes i w →
    Tendsto (fun k => odd (entry i k true) (entry i k false)
      (2*Δ * Real.exp (k*(Δ+1))) v w) atTop
      (𝓝 (derivative s Δ d v * derivative s Δ d w))
  compress : ∀ i k b, ∃ T U : E →L[ℝ] E,
    (∀ x y, ⟪x,T y⟫_ℝ = wedge (entry i k b) x y) ∧
    ∀ y ∈ S, ∀ t : ℝ, y + t • (T y) + (t*t) • (U y) ∈ C

namespace Axis

variable [CompleteSpace E] (A : Axis R S s Δ d)

theorem cancel (hg : Generates C S) (hx : Dual C x) (hy : y ∈ C) (he : ⟪x,y⟫_ℝ = 0)
    (i : Fin 3) (k : ℕ) (b : Bool) : wedge (A.entry i k b) x y = 0 := by
  obtain ⟨T,U,hT,hU⟩ := A.compress i k b
  rw [← hT]
  refine hx.linear he ⟨U y,fun t => ?_⟩
  let L : E →L[ℝ] E := 1 + t • T + (t*t) • U
  exact hg.expand L (fun z hz => hU z hz t) hy

include A in
theorem separate (hg : Generates C S) (hd : 0 < d) (i : Fin 3)
    (hx : Dual C x) (hy : y ∈ C) (he : ⟪x,y⟫_ℝ = 0)
    (hx' : R.move i x = x) (hy' : R.move i y = y) :
    ⟪x,s⟫_ℝ * ⟪y,s⟫_ℝ = 0 := by
  have h₀ : R.fixes i none := trivial
  have h₁ : R.fixes i (some x) := hx'
  have h₂ : R.fixes i (some y) := hy'
  let B (k : ℕ) := even (A.entry i k true) (A.entry i k false) (Real.exp (k*Δ))
  let D (k : ℕ) := odd (A.entry i k true) (A.entry i k false) (2*Δ * Real.exp (k*(Δ+1)))
  have hl := ((((A.value i _ _ h₁ h₂).mul (A.slope i _ _ h₀ h₀)).add
    ((A.slope i _ _ h₁ h₂).mul (A.value i _ _ h₀ h₀))).sub
    ((A.value i _ _ h₁ h₀).mul (A.slope i _ _ h₀ h₂))).sub
    ((A.slope i _ _ h₁ h₀).mul (A.value i _ _ h₀ h₂))
  have hz : Tendsto (fun k => mixed (B k) (D k) x y) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun k => ?_
    unfold B D
    rw [mixed_eq,A.cancel hg hx hy he,A.cancel hg hx hy he,sub_zero,mul_zero]
  have ht := tendsto_nhds_unique hl hz
  simp only [ground,derivative] at ht
  apply (mul_eq_zero.mp (show d^2 * (⟪x,s⟫_ℝ * ⟪y,s⟫_ℝ) = 0 by
    linarith only [ht])).resolve_left (by positivity)

end Axis

theorem simple [FiniteDimensional ℝ E] (W : Words C s) (A : Axis R S s Δ d)
    (hg : Generates C S) (ha : Acute C) (hs : ∀ i, R.move i s = s) (hd : 0 < d) :
    Module.finrank ℝ E ≤ 1 := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact R.rank ha hs (fun _ => W.visible) fun i _ _ => A.separate hg hd i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
