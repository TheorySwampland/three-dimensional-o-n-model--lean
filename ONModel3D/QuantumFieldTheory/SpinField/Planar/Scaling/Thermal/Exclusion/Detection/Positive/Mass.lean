module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Axial

/-! Normalize two conjugate insertions at dyadic separations. The
width is fixed while the lattice limit is taken. Its later removal
places the physical preparation on the unit ground state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Wall (vacuum)
open Mixing (Resolution reflection)
open Selection.Threshold (Fiber)
open Delete
open scoped Topology

namespace Axial

def width (j : ℕ) := ((2:ℝ)^j)⁻¹
def far (m : ℕ) := (2:ℝ)^(m+1)

theorem width_pos (j : ℕ) : 0 < width j := by unfold width; positivity

theorem width_limit : Tendsto width atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).inv_tendsto_atTop

theorem far_limit : Tendsto far atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).comp (tendsto_add_atTop_nat 1)

def cost (d : ℝ) (m j : ℕ) := far m ^ (2*d) * width j ^ (-d) * width j ^ (-d)

theorem cost_eq (d : ℝ) (m j : ℕ) :
    cost d m j = ((2:ℝ)^d * ((2:ℝ)^(m+j))^d)^2 := by
  rw [cost,far,width,show 2*d = d+d by ring,Real.rpow_add (by positivity),
    Real.inv_rpow (by positivity),Real.rpow_neg (by positivity),inv_inv,
    pow_add,pow_add,pow_one,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity)]
  ring

theorem small {j : ℕ} (hj : width j ≤ 1 / 4) {n : ℕ} (hn : 4 ≤ n) (m : ℕ) :
    size (width j) n < 2^m * n := by
  refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^m))
  have hp := width_pos j
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * width j * (n:ℝ))).trans_le
    (show 2 * width j * n + 1 ≤ (n:ℝ) by nlinarith)
  exact_mod_cast h

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
  {K : Family N width} {Q : ℝ × ℕ × ι → Wall.Pair}

def conjugate (J : Family N width) : Family N width := fun j i => transpose (J j i)

def shifted (N : ι → ℕ) (J : Family N width) (d : ℝ) :=
  Exterior.translated 2 N width d (sample (conjugate J))

theorem position (m j : ℕ) (i : ι) :
    Exterior.position 2 N (far m) j i = origin (2^m * N i) := by
  unfold Exterior.position far origin
  have he : (2:ℝ)^(m+1) * (N i:ℝ) = ((↑((2:ℕ)*(2^m * N i))) : ℝ) := by
    push_cast
    ring
  rw [he,Nat.floor_natCast]
  push_cast
  rfl

private theorem multiply (x y A B : ℝ) :
    B*x * (A*(B*y)) = A*B*B*(x*y) := by ring

theorem shifted_eq (K : Family N width) (d : ℝ) (m j : ℕ) (i : ι)
    (σ : SpinConfiguration 2) :
    shifted N K d (far m) j i σ = width j ^ (-d) *
      read _ (transpose (K j i)) (shift (origin (2^m*N i)) σ) := by
  change width j ^ (-d) * read _ (transpose (K j i))
    (shift (Exterior.position 2 N (far m) j i) σ) = _
  rw [position]

set_option maxHeartbeats 500000 in
theorem factor {m j : ℕ} {i : ι} {d : ℝ} {p : Wall.Pair}
    (hh : 1 ≤ size (width j) (N i)) (hs : size (width j) (N i) < 2^m*N i)
    (hx : ∀ σ, p.X σ = width j ^ (-d) * sample K j i σ)
    (hy : ∀ σ, p.Y σ = far m ^ (2*d) * shifted N K d (far m) j i σ) :
    (source p).real Set.univ = cost d m j *
      reflection (sample K j i) (sample K j i) (2^m * N i) := by
  rw [Detection.total]
  refine Eq.trans ?_ (congrArg (cost d m j * ·) (pair hh hs (K j i)))
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change p.X σ * p.Y σ = _
  rw [hx,hy,shifted_eq]
  exact multiply _ _ _ _

structure Calibrated (l : Filter ι) (N : ι → ℕ) (x : Resolution P) (χ : P.Charge)
    (K : Family N width) (D : P.E →L[ℝ] P.E) : Prop where
  scale : (2:ℝ)^(P.bottom χ) * ‖D (P.ground χ)‖ = 1
  observed : ∀ᶠ j in atTop, ∀ m : ℕ, 3 ≤ m+j →
    Tendsto (fun i => reflection (sample K j i) (sample K j i) (2^m * N i)) l
      (𝓝 (‖D (x.state (m+j))‖^2))

variable {x : Resolution P} {D : P.E →L[ℝ] P.E} {M : ℝ}

theorem Calibrated.limit (hc : Calibrated l N x χ K D)
    (hp : Point P χ l atTop N width x K M) (m : ℕ) :
    Tendsto (fun j => cost (P.bottom χ) m j * ‖D (x.state (m+j))‖^2)
      atTop (𝓝 1) := by
  have h := (((D.continuous.tendsto _).comp hp.limit).norm.const_mul
    ((2:ℝ)^(P.bottom χ))).pow 2
  rw [hc.scale,one_pow] at h
  have hm : Tendsto (fun j => m+j) atTop atTop := tendsto_atTop_mono
    (fun j => Nat.le_add_left j m) tendsto_id
  refine (h.comp hm).congr fun j => ?_
  simp only [comp_apply,map_smul,norm_smul,Real.norm_of_nonneg
    (Real.rpow_pos_of_pos (by positivity : (0:ℝ) < 2^(m+j)) _).le,cost_eq]
  ring

end Axial


variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : Fiber} {χ : P.Charge}
  {K : Family N Axial.width} {Q : ℝ × ℕ × ι → Wall.Pair}
  {x : Resolution P} {D : P.E →L[ℝ] P.E} {M : ℝ}

set_option maxHeartbeats 500000 in
theorem mass (hn : Tendsto N l atTop) (hp : Point P χ l atTop N Axial.width x K M)
    (hc : Axial.Calibrated l N x χ K D)
    (hx : Represents l atTop Axial.width (P.bottom χ) (sample K) Q)
    (hy : Exterior.Represents l atTop (Axial.shifted N K (P.bottom χ)) (P.bottom χ) Q) :
    Tendsto (fun z : ℕ × ℕ × ι => (source (Q (Axial.far z.1,z.2))).real Set.univ)
      (atTop.curry (atTop.curry l)) (𝓝 1) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_curry_iff.mpr ?_
  filter_upwards [Axial.far_limit.eventually (eventually_curry_iff.mp hx),
    Axial.far_limit.eventually (eventually_curry_iff.mp hy)] with m hm hm'
  refine eventually_curry_iff.mpr ?_
  filter_upwards [eventually_curry_iff.mp hm,eventually_curry_iff.mp hm',hc.observed,
    Axial.width_limit.eventually_le_const (by norm_num : (0:ℝ) < 1/4),eventually_ge_atTop 3,
    Metric.tendsto_nhds.mp (hc.limit hp m) _ (half_pos hε)] with j hj hj' h₁ h₂ h₃ h₄
  have ht := (h₁ m (by omega)).const_mul (Axial.cost (P.bottom χ) m j)
  filter_upwards [hj,hj',hn.eventually_ge_atTop 4,
    (size_large (Axial.width_pos j) hn).eventually_ge_atTop 1,
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi hi' h₅ h₆ h₇
  rw [Axial.factor (m := m) (j := j) (i := i) (K := K) (d := P.bottom χ)
    h₆ (Axial.small h₂ h₅ m) hi hi']
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add h₇ h₄).trans_eq (add_halves ε))
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
