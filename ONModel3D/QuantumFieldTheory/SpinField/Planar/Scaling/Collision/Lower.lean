module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Quadratic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower.Limit

/-! Strong lowering in a reflected square. The first two coefficients
are available before a charge cap is known. With a cap the same
mixture of radii works for all surviving charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower

open Filter
open Descent (entry rate)
open scoped Topology

def Lowers (ν : State) (z : UnitFn) (Δ c : ℝ) (i : ℕ) (m : ℝ) : Prop :=
  Tendsto (fun p =>
    let F := direct ν z c p.2 (mix Δ p.1 p.2)
    entry F i 1 i 1 - 2*m*entry F i 0 (i-1) 1 + m^2*entry F (i-1) 0 (i-1) 0)
    spread (𝓝 0)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
  {Δ c : ℝ} {b : ℕ → ℝ} {d i : ℕ}

theorem zero (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hp : 0 < c) : Lowers ν z Δ c 0 0 := by
  have h0 := (mix_edges h hg hu hp).direct false false
  refine h0.congr fun p => ?_
  simp only [mul_zero,zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,add_zero]
  rfl

theorem first (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hp : 0 < c) : Lowers ν z Δ c 1 1 := by
  have he := mix_edges h hg hu hp
  have ht := (he.first.sub ((mix_unit h hg hu).const_mul (2*(1:ℝ)))).add
    (tendsto_const_nhds (x := (1:ℝ)^2 * 1))
  norm_num at ht
  refine ht.congr fun p => ?_
  have hv : entry (direct ν z c p.2 (mix Δ p.1 p.2)) 0 0 0 0 = 1 :=
    congrArg Complex.re ((Descent.surface h.free z p.2.2 0 ((wall c).height p.2.2)
      (Cloud.cube_prob (n := p.2.2) (x := 0) (r := p.2.1)).1 (mix_nonneg Δ p.1 p.2)).direct.vacuum)
  simp only [Nat.sub_self, hv,one_pow,mul_one]
  rfl

theorem second (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (hp : 0 < c) :
    Lowers ν z Δ c 2 (slope ν z Δ) := by
  have hh := (mix_edges h hg hu hp).direct true true
  have ht := ((cross_mix h hg hu hc hp).sub
    ((single_mix h hg hu hc hp).const_mul (2*slope ν z Δ))).add
    (hh.const_mul (slope ν z Δ ^ 2))
  rw [show powerKernel Δ 0 (image c) * slope ν z Δ * slope ν z Δ -
    2*slope ν z Δ * (powerKernel Δ 0 (image c) * slope ν z Δ) + slope ν z Δ ^ 2 *
      outerEdge (powerKernel Δ 0 (image c)) true true = 0 from by simp [outerEdge]; ring] at ht
  refine ht.congr fun p => ?_
  simp only [direct_cross h.toRegular]
  rfl

theorem highest (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hu : UnitCovariance μ Δ) (hc : CollisionLaw μ Δ b) (hp : 0 < c)
    (hd : Terminal.Degree b d) (hk : 2 ≤ d) (hi : i ≤ d) : Lowers ν z Δ c i (rate d i) := by
  cases i with
  | zero => rw [Descent.rate_zero]; exact zero h hg hu hp
  | succ j =>
    have h2 := contact_mix h hg hu hc
    rw [slope_highest h hg hu hc hd hk] at h2
    exact (mix_edges h hg hu hp).square hd.pos
      (fun p n hj => mix_cap h hg hc hp p n (hd.zero _ hj)) h2 hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Lower
end
