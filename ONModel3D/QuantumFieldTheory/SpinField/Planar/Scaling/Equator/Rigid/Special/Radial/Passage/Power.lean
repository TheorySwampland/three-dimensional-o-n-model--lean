module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Rescale
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Rescale
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-! Each derivative of the rescaled time window gains an inverse power
of the radius. The scaling of the original window is differentiated by
commuting with the time generator. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : ℝ → Motion H} {R : ℝ × ℂ → Motion H} {heat : ℝ → H →L[ℂ] H}
    {g : Germ R heat (Fin 3)} {A : ℝ → VonNeumannAlgebra H} {V : Motion H} {Ω : H}
    {r q a : ℝ} {v : H}

omit [CompleteSpace H] in
private theorem scalar_energy (hv : v ∈ orbit U) (c : ℂ) : energy U (c • v) = c • energy U v := by
  have hd : HasDerivAt (fun t => U t v) (deriv (fun t => U t v) 0) 0 :=
    ((mem_orbit.mp hv).differentiable (by simp) 0).hasDerivAt
  have h : HasDerivAt (fun t => c • U t v) (c • deriv (fun t => U t v) 0) 0 := hd.const_smul c
  rw [energy,funext (fun t => map_smul (U t) c v),h.deriv,energy,smul_comm]

omit [CompleteSpace H] in
theorem op_orbit (Φ : Heated U heat J) (hc : Clock U heat) (h : J) (ha : 0 < a) (v : H) :
    Φ.op h a a v ∈ orbit U := by
  have hl := Φ.left h (half_pos ha) ha (half_pos ha).le
  rw [add_halves] at hl
  rw [← hl]
  exact hc.regular _ (half_pos ha) _

omit [CompleteSpace H] in
private theorem dot_op (Φ : Heated U heat J) (h : J) (ha : 0 < a) (hv : v ∈ orbit U) :
    Φ.op (Φ.dot h) a a v = Complex.I • (energy U (Φ.op h a a v) - Φ.op h a a (energy U v)) := by
  rw [Φ.moving h ha ha v hv,sub_right_comm,sub_self,zero_sub,smul_neg,smul_smul,
    Complex.I_mul_I,neg_one_smul,neg_neg]

/-- The successive negative time derivatives of the same window. -/
def profile (r : ℝ) (hr : 0 < r) : ℕ → Fin 3 → Test
  | 0 => window r hr
  | j+1 => fun k => (profile r hr j k).back

variable (d : Dilation g A Ω V q)
include d

theorem scaled_energy (hv : v ∈ orbit (time R)) :
    V (energy (time R) v) = (q:ℂ) • energy (time R) (V v) := by
  have hd (u : H) (hu : u ∈ orbit (time R)) :
      HasDerivAt (fun t => time R t u) (deriv (fun t => time R t u) 0) 0 :=
    ((mem_orbit.mp hu).differentiable (by simp) 0).hasDerivAt
  have h₁ := (V.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hd v hv)
  have h₂ : HasDerivAt (fun t => time R t (V v)) (deriv (fun t => time R t (V v)) 0) (q * 0) := by
    rw [mul_zero]
    exact hd _ (d.orbit_mem hv)
  have h₃ : HasDerivAt (fun t : ℝ => q*t) q 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).const_mul q
  have h₄ := h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (d.time_eq t v).symm)
  rw [energy,map_smul,energy,← smul_comm,Complex.coe_smul]
  exact congrArg ((-Complex.I) • ·) (h₄.unique (h₂.scomp 0 h₃))

variable (hR : Shift R) (hT : ∀ a, 0 ≤ a → ∀ p v, heat a (R p v) = R p (heat a v))
    (hc : Clock (time R) heat)
local notation "Φ" => g.heated hR hT

include hc in
theorem profile_scale (hr : 0 < r) (ha : 0 < a) (j : ℕ) (v : H) :
    V ((Φ).op (profile r hr j) a a v) = (q:ℂ)^(j+1) •
      (Φ).op (profile (q*r) (mul_pos d.positive hr) j) (q*a) (q*a) (V v) := by
  induction j generalizing v with
  | zero =>
    rw [pow_one,Complex.coe_smul]
    exact d.smeared_eq hR hr ha v
  | succ j ih =>
    have hq := mul_pos d.positive ha
    let h := profile r hr j
    let k := profile (q*r) (mul_pos d.positive hr) j
    have hs (w : H) (hw : w ∈ orbit (time R)) :
        V ((Φ).op ((Φ).dot h) a a w) =
          (q:ℂ)^(j+1+1) • (Φ).op ((Φ).dot k) (q*a) (q*a) (V w) := by
      rw [dot_op _ _ ha hw,map_smul,map_sub,scaled_energy d (op_orbit Φ hc h ha w)]
      unfold h
      rw [ih,ih,scaled_energy d hw,map_smul]
      rw [scalar_energy (op_orbit Φ hc k hq (V w)),dot_op _ _ hq (d.orbit_mem hw)]
      unfold k
      rw [pow_succ _ (j+1)]
      module
    have hl := (V.continuous.comp ((Φ).op ((Φ).dot h) a a).continuous).tendsto v
    have hr' := (((Φ).op ((Φ).dot k) (q*a) (q*a)).continuous.comp V.continuous).tendsto v
    refine tendsto_nhds_unique ((hl.comp (hc.strong v)).congr' ?_)
      ((hr'.comp (hc.strong v)).const_smul ((q:ℂ)^(j+1+1)))
    filter_upwards [self_mem_nhdsWithin] with s hs' using hs _ (hc.regular _ hs' v)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage
