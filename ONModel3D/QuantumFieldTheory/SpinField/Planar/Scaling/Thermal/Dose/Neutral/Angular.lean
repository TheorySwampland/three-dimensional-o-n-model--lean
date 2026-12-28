module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Rank
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Relaxation
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Read the angular coefficients using the vacuum endpoint.
The even and odd radial steps are normalized by their respective
thresholds. Convergence to their fixed spaces needs no bound on the
spectral gap above either threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral

open Filter
open StatisticalMechanics.PhaseDiagram.Infrared (tendsto_pow_of_positive_contraction)
open scoped InnerProductSpace Topology

/-- The transverse vectors can be taken from the odd one-leg
orbit perpendicular to the tested direction. In the even channel
the empty set suffices. -/
structure Channel {E : Type*} (valid : Option E → Prop) where
  H : Type
  [normed : NormedAddCommGroup H]
  [innerSpace : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  heat : H →L[ℝ] H
  positive : ∀ x, 0 ≤ ⟪x,heat x⟫_ℝ
  symmetric : ∀ x y, ⟪heat x,y⟫_ℝ = ⟪x,heat y⟫_ℝ
  bounded : ∀ x, ‖heat x‖ ≤ ‖x‖
  state : Option E → H
  first : H
  transverse : Set H
  level : ∀ x, heat x = x → ∃ c : ℝ,
    x - c • first ∈ (Submodule.span ℝ transverse).topologicalClosure
  orthogonal : ∀ v, valid v → ∀ x ∈ transverse, ⟪state v,x⟫_ℝ = 0

attribute [instance] Channel.normed Channel.innerSpace Channel.complete

namespace Channel

variable {E : Type*} {valid : Option E → Prop} (A : Channel valid)

/-- One step is reserved for preparing the two magnetic legs
strictly inside the common sphere. -/
def gram (k : ℕ) : MatrixElement E :=
  fun v w => ⟪A.state v,(A.heat^(k-1)) (A.state w)⟫_ℝ

theorem comm (k : ℕ) (v w : Option E) : A.gram k v w = A.gram k w v := by
  have hs : A.heat.toLinearMap.IsSymmetric := A.symmetric
  have hp : (A.heat^(k-1)).toLinearMap.IsSymmetric := by
    rw [ContinuousLinearMap.toLinearMap_pow]
    exact hs.pow _
  unfold gram
  rw [real_inner_comm]
  exact hp _ _

theorem project (w : Option E) :
    ∃ c : ℝ, ∀ v, valid v → Tendsto (fun k => A.gram k v w) atTop
      (𝓝 (c * ⟪A.state v,A.first⟫_ℝ)) := by
  obtain ⟨x,hx,ht⟩ := tendsto_pow_of_positive_contraction A.heat A.positive A.symmetric
    A.bounded (A.state w)
  obtain ⟨c,hc⟩ := A.level x hx
  refine ⟨c,fun v hv => ?_⟩
  have h : (Submodule.span ℝ A.transverse).topologicalClosure ≤ (ℝ ∙ A.state v)ᗮ := by
    refine Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_orthogonal _)
    exact Submodule.span_le.mpr fun _ hy =>
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (A.orthogonal v hv _ hy)
  have hz := Submodule.mem_orthogonal_singleton_iff_inner_right.mp (h hc)
  rw [inner_sub_right,real_inner_smul_right,sub_eq_zero] at hz
  rw [← hz]
  exact (tendsto_const_nhds (x := A.state v)).inner (𝕜 := ℝ)
    (ht.comp (tendsto_sub_atTop_nat 1))

theorem product {g : Option E → ℝ} (h₀ : valid none)
    (h : ∀ v, valid v → Tendsto (fun k => A.gram k v none) atTop (𝓝 (g v)))
    {v w : Option E} (hv : valid v) (hw : valid w) :
    Tendsto (fun k => g none * A.gram k v w) atTop (𝓝 (g v * g w)) := by
  obtain ⟨a,ha⟩ := A.project none
  obtain ⟨b,hb⟩ := A.project w
  have h₁ := tendsto_nhds_unique (h none h₀) (ha none h₀)
  have h₂ := tendsto_nhds_unique (h v hv) (ha v hv)
  have h₃ := tendsto_nhds_unique (h w hw) ((hb none h₀).congr fun k => A.comm k none w)
  rw [h₂,h₃,show a * ⟪A.state v,A.first⟫_ℝ * (b * ⟪A.state none,A.first⟫_ℝ) =
    g none * (b * ⟪A.state v,A.first⟫_ℝ) by rw [h₁]; ring]
  exact (hb v hv).const_mul _

end Channel

namespace Angular

def step (k : ℕ) := Real.exp (-(k:ℝ))

theorem step_limit : Tendsto step atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_neg_atTop_nhds_zero.comp
    tendsto_natCast_atTop_atTop,Eventually.of_forall fun _ => Real.exp_pos _⟩

def response (c a t : ℝ) := c * (1-t)^a

theorem slope (c a : ℝ) : HasDerivAt (response c a) (-a*c) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).const_sub 1).rpow_const
    (p := a) (.inl (by norm_num))).const_mul c
  change HasDerivAt (fun t : ℝ => c * (1-t)^a) (-a*c) 0
  simpa only [sub_zero,Real.one_rpow,mul_one,neg_mul,one_mul,mul_neg,mul_comm c] using hd

theorem mean (c a : ℝ) :
    Tendsto (fun k => (response c a (step k) + response c a (-step k)) / 2) atTop
      (𝓝 c) := by
  have ht : Tendsto step atTop (𝓝 0) := step_limit.mono_right nhdsWithin_le_nhds
  have hu := (slope c a).continuousAt.tendsto
  have hs : Tendsto (fun k => -step k) atTop (𝓝 0) := by simpa using ht.neg
  have he : (response c a 0 + response c a 0) / 2 = c := by
    simp only [response,sub_zero,Real.one_rpow,mul_one]
    ring
  have h := ((hu.comp ht).add (hu.comp hs)).div_const 2
  rw [he] at h
  exact h

theorem difference (c a : ℝ) :
    Tendsto (fun k => (response c a (step k) - response c a (-step k)) / (2 * step k))
      atTop (𝓝 (-a*c)) := by
  have hp := slope c a
  have hn : HasDerivAt (fun t => response c a (-t)) ((-a*c)*(-1)) 0 := by
    have h0 : HasDerivAt (response c a) (-a*c) (-(0:ℝ)) := by rwa [neg_zero]
    exact h0.comp 0 (hasDerivAt_id' (0:ℝ)).neg
  have ht := ((hp.sub hn).tendsto_slope_zero_right.comp step_limit).div_const 2
  rw [show (-a*c- -a*c*(-1))/2 = -a*c by ring] at ht
  refine ht.congr fun k => ?_
  simp only [Function.comp_apply,Pi.sub_apply,zero_add,neg_zero,sub_self,sub_zero,smul_eq_mul]
  rw [inv_mul_eq_div,div_div,mul_comm (step k)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {S : Set E} {R : Turns C} {s : E}
    {Δ d : ℝ} {i : Fin 3} {F : ℕ → Bool → MatrixElement E}

/-- Power of the dipole with one endpoint in the vacuum. -/
def exponent (Δ d : ℝ) : Option E → ℝ
  | none => -(2*Δ)
  | some _ => d-2*Δ

/-- The normalized heat steps on the two half-turn eigenspaces.
The last field is just the collinear two- and three-point identity,
with the second radial endpoint in the vacuum. -/
structure Pairing (R : Turns C) (i : Fin 3) (s : E) (Δ d : ℝ)
    (F : ℕ → Bool → MatrixElement E) where
  plus : Channel (R.fixes i)
  minus : Channel (R.fixes i)
  matrix : ∀ v w, R.fixes i v → R.fixes i w → ∀ᶠ k : ℕ in atTop,
    Real.exp (k*Δ) * F k true v w = plus.gram k v w + step k * minus.gram k v w ∧
    Real.exp (k*Δ) * F k false v w = plus.gram k v w - step k * minus.gram k v w
  dipole : ∀ v, R.fixes i v → ∀ᶠ k : ℕ in atTop,
    Real.exp (k*Δ) * F k true v none = response (ground s v) (exponent Δ d v) (step k) ∧
    Real.exp (k*Δ) * F k false v none = response (ground s v) (exponent Δ d v) (-step k)

namespace Pairing

variable (A : Pairing R i s Δ d F) {v w : Option E}

theorem vacuum (hv : R.fixes i v) :
    Tendsto (fun k => A.plus.gram k v none) atTop (𝓝 (ground s v)) ∧
    Tendsto (fun k => A.minus.gram k v none) atTop (𝓝 (derivative s Δ d v)) := by
  have hr := (A.matrix v none hv trivial).and (A.dipole v hv)
  constructor
  · refine (mean (ground s v) (exponent Δ d v)).congr' ?_
    filter_upwards [hr] with k hk
    rw [← hk.2.1,← hk.2.2,hk.1.1,hk.1.2]
    ring
  · have he : derivative s Δ d v = -exponent Δ d v * ground s v := by
      cases v <;> simp only [derivative,exponent,ground] <;> ring
    rw [he]
    refine (difference (ground s v) (exponent Δ d v)).congr' ?_
    filter_upwards [hr] with k hk
    have hp : 0 < step k := Real.exp_pos _
    rw [← hk.2.1,← hk.2.2,hk.1.1,hk.1.2,div_eq_iff (by positivity)]
    ring

include A in
theorem value (hv : R.fixes i v) (hw : R.fixes i w) :
    Tendsto (fun k => even (F k true) (F k false) (Real.exp (k*Δ)) v w)
      atTop (𝓝 (ground s v * ground s w)) := by
  have ht := A.plus.product (g := ground s) trivial (fun _ h => (A.vacuum h).1) hv hw
  refine ht.congr' ?_
  filter_upwards [A.matrix v w hv hw] with k hk
  have he : ground s none = 1 := rfl
  rw [even,he,one_mul,← mul_div_assoc,mul_add,hk.1,hk.2]
  ring

include A in
theorem slope (hv : R.fixes i v) (hw : R.fixes i w) :
    Tendsto (fun k => odd (F k true) (F k false)
      (2*Δ * Real.exp (k*(Δ+1))) v w) atTop
      (𝓝 (derivative s Δ d v * derivative s Δ d w)) := by
  have ht := A.minus.product (g := derivative s Δ d) trivial
    (fun _ h => (A.vacuum h).2) hv hw
  refine ht.congr' ?_
  filter_upwards [A.matrix v w hv hw] with k hk
  have hp : 0 < step k := Real.exp_pos _
  have hexp : Real.exp (k*(Δ+1)) = Real.exp (k*Δ) / step k := by
    rw [mul_add,mul_one,Real.exp_add,step,Real.exp_neg,div_inv_eq_mul]
  have he : derivative s Δ d none = 2*Δ := rfl
  rw [odd,he,hexp]
  have hsub := congrArg₂ (· - ·) hk.1 hk.2
  rw [← mul_sub] at hsub
  have he' : Real.exp (k*Δ) * (F k true v w - F k false v w) =
      2 * step k * A.minus.gram k v w := by linarith only [hsub]
  rw [show 2*Δ * (Real.exp (k*Δ) / step k) * ((F k true v w - F k false v w) / 2) =
    Δ / step k * (Real.exp (k*Δ) * (F k true v w - F k false v w)) by ring,he']
  field_simp

end Pairing

end Angular

/-- Use the two angular heat steps to produce the tests of the
supporting pair without any further spectral continuity assumptions. -/
def axisOfPair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ProperCone ℝ E} {S : Set E} {R : Turns C} {s : E} {Δ d : ℝ}
    (F : Fin 3 → ℕ → Bool → MatrixElement E)
    (A : ∀ i, Angular.Pairing R i s Δ d (F i))
    (h : ∀ i k b, ∃ T U : E →L[ℝ] E,
      (∀ x y, ⟪x,T y⟫_ℝ = wedge (F i k b) x y) ∧
      ∀ y ∈ S, ∀ t : ℝ, y + t • (T y) + (t*t) • (U y) ∈ C) :
    Axis R S s Δ d :=
  ⟨F,fun i _ _ => (A i).value,fun i _ _ => (A i).slope,h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral
end
