module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial.Ordered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Trial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Trial

/-! A common bound on finite thermal trials passes to all physical matrix elements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light.Slab
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Config Row)
open Planar.Recovery.Plane.Sheet.Mirror (Gate gate reflection)
open Planar.Recovery.Plane.Sheet.Mirror.Time (translate Bounded)
open Word (Regular Period limits)
open Surface.Plane (Whole unitVector step)
open Surface.Plane.Edge (digit)
open scoped Topology ComplexInnerProductSpace Matrix.Norms.L2Operator

open scoped Matrix
open Surface.Plane.Speed.Mirror.Time (Span)

variable (β : Length.Band) (P : Period)

open Light.Frequency (displacedSample)
open Cancellation (mem_offsets)
open Lower.Duality (trial filtered inner_filtered)

section

variable (q : ℕ → ℕ+) (hq : Tendsto (fun i => (q i).val) atTop atTop)
  {s t u w : Finset Bit}

def testAt (D : ℕ) (v : ℕ × ℕ) (U V : P.Op v) : P.Op v →ₗ[ℂ] ℂ where
  toFun M := finish β P q D v (Uᴴ * M * V)
  map_add' M N := by rw [mul_add,add_mul,map_add]
  map_smul' z M := by rw [mul_smul_comm,smul_mul_assoc,map_smul]; rfl

include hq in
theorem testAt_ordered (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ) (B : Matrix (Row t) (Row t) ℂ)
    (hd : Disjoint u w) {k j l D : ℕ} (hk : 0 < k) (hl : 0 < l)
    (hD : 2*k+2*j+2*l = D) :
    Tendsto (fun v => testAt β P q D v (P.present v A) (P.present v B)
      (K β P v^(2*k) * P.present v X * K β P v^(2*j) * P.present v Y * K β P v^(2*l)))
      limits (𝓝 ⟪digit β s A ((unitVector β)),(step β^k * digit β u X * step β^j *
        digit β w Y * step β^l) (digit β t B ((unitVector β)))⟫) := by
  have h := ordered β P q hq (star A) X Y B hd hk hl hD
  simp only [Surface.Plane.Edge.digit_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right] at h ⊢
  refine h.congr' ?_
  filter_upwards [P.present_star A] with v hv
  change P.present v (star A) = _ at hv
  rw [hv]
  change _ = finish β P q D v ((P.present v A)ᴴ * _ * P.present v B)
  simp only [mul_assoc]

end

private theorem testAt_trial (P : Period) (β : Length.Band)
    (q : ℕ → ℕ+) (hq : Tendsto (fun i => (q i).val) atTop atTop)
    {s t u w : Finset Bit} (A : Matrix (Row s) (Row s) ℂ) (X : Matrix (Row u) (Row u) ℂ)
    (Y : Matrix (Row w) (Row w) ℂ) (B : Matrix (Row t) (Row t) ℂ) (hd : Disjoint u w)
    (p : (ℤ → ℂ) →ₗ[ℂ] ℂ) {m L : ℕ} (hL : 100*m < L) :
    Tendsto (fun v => testAt β P q (4*L) v (P.present v A) (P.present v B)
        (trial (K β P v) (P.present v X) (P.present v Y) p m L))
      limits (𝓝 (inner ℂ (digit β s A (unitVector β))
        (filtered (step β) (digit β u X) (digit β w Y) p m L
          (digit β t B (unitVector β))))) := by
  have hv (x y : Whole β) (c : ℂ) : inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right x y c
  simp only [trial, filtered, map_sum, map_smul, smul_eq_mul, sum_apply, smul_apply, inner_sum, hv]
  refine tendsto_finsetSum _ fun j hj => ?_
  have hjL := (mem_offsets.mp hj).trans_lt hL
  by_cases hpos : 0 ≤ j
  · simp only [hpos, ite_true]
    exact (testAt_ordered β P q hq A X Y B hd (k := L-j.natAbs) (j := j.natAbs) (l := L)
      (by omega) (by omega) (show 2*(L-j.natAbs)+2*j.natAbs+2*L = 4*L by omega)).const_mul _
  · simp only [hpos, ite_false]
    exact (testAt_ordered β P q hq A Y X B hd.symm (k := L) (j := j.natAbs) (l := L-j.natAbs)
      (by omega) (by omega) (show 2*L+2*j.natAbs+2*(L-j.natAbs) = 4*L by omega)).const_mul _

theorem trial_bound (P : Period) (β : Length.Band)
    {u w : Finset Bit} (X : Matrix (Row u) (Row u) ℂ) (Y : Matrix (Row w) (Row w) ℂ)
    (hd : Disjoint u w) {m H L : ℕ} {p : (ℤ → ℂ) →ₗ[ℂ] ℂ}
    (hp : Cancellation m H p) (hL : 100*m < L) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ᶠ v in limits,
      ‖trial (K β P v) (P.present v X) (P.present v Y) p m L‖ ≤ ‖K β P v‖^(4*L)*δ) (x y : Whole β) :
    ‖p (displacedSample (step β) (digit β u X) (digit β w Y) x y L)‖ ≤ ‖x‖*(δ*‖y‖) := by
  let T := filtered (step β) (digit β u X) (digit β w Y) p m L
  have hT : ‖T‖ ≤ δ := by
    refine bound_of_trials P β (4*L) (fun v => trial (K β P v) (P.present v X) (P.present v Y) p m L)
      T hδ h ?_ (fun q hq _ A => gram β P q hq A) (digit_dense β)
    intro q hq s t A B
    exact testAt_trial P β q hq A X Y B hd p hL
  rw [← inner_filtered (step β) (digit β u X) (digit β w Y) x y hp L]
  exact (norm_inner_le_norm x (T y)).trans (mul_le_mul_of_nonneg_left
    ((T.le_opNorm y).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg y))) (norm_nonneg x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Trial
end
