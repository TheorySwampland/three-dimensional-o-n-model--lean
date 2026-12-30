module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Taylor
import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith

/-! A limit of current matrix elements can be transferred across a fixed
positive time interval. The regularizing heat is removed before the
limit of the time tests. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {ι : Type*} {l : Filter ι}

private theorem iterated {f : ι × ℝ → ℂ} {g : ι → ℂ} {z : ℂ}
    (h : ∀ i, Tendsto (fun e => f (i,e)) (𝓝[>] 0) (𝓝 (g i))) :
    Tendsto f (l.curry (𝓝[>] 0)) (𝓝 z) ↔ Tendsto g l (𝓝 z) := by
  constructor
  · intro hf
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [eventually_curry_iff.mp (Metric.tendsto_nhds.mp hf (ε/2) (half_pos hε))] with i hi
    exact (le_of_tendsto ((h i).dist (tendsto_const_nhds (x := z)))
      (hi.mono fun _ he => he.le)).trans_lt (half_lt_self hε)
  · intro hg
    refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
    filter_upwards [Metric.tendsto_nhds.mp hg ε hε] with i hi
    exact ((h i).dist (tendsto_const_nhds (x := z))).eventually_lt_const hi

private theorem phase_limit {g : ι → ℂ} {z : ℂ} (k : ℕ) :
    Tendsto (fun i => Complex.I^k * (g i-z)) l (𝓝 0) ↔ Tendsto g l (𝓝 z) := by
  conv_rhs => rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul]

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {heat : ℝ → H →L[ℂ] H} {b : ℝ}
    (Φ : Heated U heat J) (hc : Clock U heat) (hU : Group U)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪heat a v,w⟫_ℂ = ⟪v,heat a w⟫_ℂ)
    (hr : ∀ h a, 0 < a → ∀ v w, ⟪v,Φ.op h a a w⟫_ℂ = ⟪Φ.op h a a v,w⟫_ℂ)

/-- A sequence of tests with all its time derivatives. Derivatives of order
at least three have vanishing mass in the large scale limit. -/
structure Series (Φ : Heated U heat J) (l : Filter ι) (A : ι → ℕ → J) : Prop where
  dot : ∀ i j, Φ.dot (A i j) = A i (j+1)
  small : ∀ j ≥ 3, ∃ C : ι → ℝ, Tendsto C l (𝓝 0) ∧
    ∀ᶠ i in l, ∀ s ∈ Ioc (0:ℝ) 1, s^3 * ‖Φ.op (A i j) s s‖ ≤ C i

include hU hsym hr in
/-- The two scalar limits are equal after moving the whole heat interval
across the test. The higher time derivatives have zero limit at both ends. -/
theorem across {A : ι → ℕ → J} (hA : Series Φ l A) (u v : H) (hb : 0 < b) {z : ℂ}
    (he : ∀ j, Tendsto (fun i => ⟪Φ.field hc (A i j) ⟨heat b u,hc.regular _ hb _⟩,v⟫_ℂ) l
      (𝓝 (if j = 0 then z else 0))) :
    ∀ j, Tendsto (fun i => ⟪u,Φ.field hc (A i j) ⟨heat b v,hc.regular _ hb _⟩⟫_ℂ) l
      (𝓝 (if j = 0 then z else 0)) := by
  let F (p : ι × ℝ) (j : ℕ) (s : ℝ) :=
    Complex.I^j * (bridge Φ (A p.1 j) u v b p.2 s - if j = 0 then z else 0)
  let m := l.curry (𝓝[>] (0:ℝ))
  have hd : ∀ᶠ p in m, ∀ s ∈ Icc (0:ℝ) b, ∀ j, HasDerivAt (F p j) (F p (j+1) s) s := by
    refine eventually_curry_iff.mpr (.of_forall fun i => ?_)
    filter_upwards [self_mem_nhdsWithin] with e he' s hs j
    have h := bridge_derivative Φ hc hU hsym (A i j) u v he' hs
    refine ((h.sub_const (if j = 0 then z else 0)).const_mul (Complex.I^j)).congr_deriv ?_
    simp only [F,hA.dot,Nat.succ_ne_zero,ite_false,sub_zero,pow_succ,mul_assoc]
  have hg (k : ℕ) (hk : 3 ≤ k) : ∃ B : ι × ℝ → ℝ, Tendsto B m (𝓝 0) ∧
      ∀ᶠ p in m, ∀ s ∈ Icc (0:ℝ) b, (min s (b-s))^3 * ‖F p k s‖ ≤ B p := by
    obtain ⟨C,hC,hg⟩ := hA.small k hk
    have ht := (hC.comp (show Tendsto Prod.fst m l from tendsto_fst.mono_left curry_le_prod)).const_mul
      ((b+1)^3 * ‖u‖ * ‖v‖)
    rw [mul_zero] at ht
    refine ⟨_,ht,eventually_curry_iff.mpr (hg.mono fun i hi => ?_)⟩
    filter_upwards [self_mem_nhdsWithin] with e he' s hs
    simp only [F,ite_eq_right (by omega : k ≠ 0),sub_zero,norm_mul,norm_pow,Complex.norm_I,
      one_pow,one_mul,Function.comp_apply]
    exact bridge_bound Φ hc _ u v hb he' hs hi
  have hlim (j : ℕ) : Tendsto (fun p => F p j b) m (𝓝 0) :=
    (phase_limit j).mpr ((iterated (fun i => bridge_end Φ hc hsym hr (A i j) u v hb)).mpr (he j))
  intro j
  exact (iterated (f := fun p => bridge Φ (A p.1 j) u v b p.2 0)
    (fun i => bridge_zero Φ hc (A i j) u v hb)).mp
    ((phase_limit j).mp (transfer hb hd hg hlim j))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
