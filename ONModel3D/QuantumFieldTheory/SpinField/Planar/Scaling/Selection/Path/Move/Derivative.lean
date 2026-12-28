module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Agree
import Mathlib.Tactic.Abel

/-! Differentiate a moving polynomial by a second, much smaller,
increment. The coefficient bound may depend on the cutoff. A change
of one in the cutoff is absorbed only after fixing the required
accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {ι κ X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι} {b : Filter κ}
    {a : ι → ℝ} {x : ι → X} {p q : Family ι X E}
    {r : ι → ℝ} {z : ι → X}

open Secant

theorem remainder (hp : BoundedCoeff l p) (hx : Tendsto x l (𝓝 0))
    (hz : z =O[l] r) (hr : Tendsto r l (𝓝 0)) (m : ℕ) :
    (fun i => jet p (m+1) (x+z) i - jet p (m+1) x i -
      jet (derivative p) m x i (z i)) =O[l] fun i => r i ^ 2 := by
  have hh : (fun i => ∑ j ∈ range m, rebase p x (m+1) i (j+2) (fun _ => z i))
      =O[l] fun i => r i ^ 2 := by
    refine IsBigO.fun_sum (A := fun j i => term (rebase p x (m+1)) (j+2) z i) ?_
    intro j _
    exact ((rebase_bound hp hx (m+1)).term_le (j+2) z).trans (power hz hr (by omega))
  refine hh.congr_left fun i => ?_
  rw [derivative_jet, jet, jet, Pi.add_apply, difference, sum_range_succ',
    Nat.sub_zero, add_sub_cancel_right]
  refine sum_congr rfl fun j _ => ?_
  simp only [rebase, show m+1+1-(j+2) = m-j by omega, Nat.succ_sub_succ_eq_sub]

theorem difference_bound (hp : BoundedCoeff l p) (ha : Tendsto a l (𝓝 0))
    (hx : x =O[l] a) {N m : ℕ} (hN : 0 < N)
    (hz : z =O[l] fun i => a i ^ N) (hm : N*2 ≤ m) :
    (fun i => jet p m (x+z) i - jet p m x i -
      jet (derivative p) m x i (z i)) =O[l] fun i => a i ^ (N*2) := by
  have hr : Tendsto (fun i => a i ^ N) l (𝓝 0) := by
    simpa only [zero_pow hN.ne'] using ha.pow N
  have hv : (fun i => a i ^ N) =O[l] a := by
    have he := norm_power ha (show 1 ≤ N by omega)
    simpa only [← norm_pow, pow_one, isBigO_norm_left, isBigO_norm_right] using he
  have h₁ := lower hp hx ha (Nat.le_succ m) (Nat.le_succ_of_le hm)
  have h₂ : (fun i => jet p (m+1) (x+z) i - jet p m (x+z) i)
      =O[l] fun i => a i ^ (N*2) :=
    lower hp (hx.add (hz.trans hv)) ha (Nat.le_succ m) (Nat.le_succ_of_le hm)
  have h₃ := remainder hp (hx.trans_tendsto ha) hz hr m
  simp only [← pow_mul] at h₃
  refine ((h₃.add h₁).sub h₂).congr_left fun i => ?_
  abel

theorem perturbation (hp : BoundedCoeff l p) (ha : Tendsto a l (𝓝 0))
    (hx : x =O[l] a) {v : ι → X} {N m : ℕ} (hN : 0 < N)
    (hv : v =O[l] fun _ => (1:ℝ)) (hm : N*2 ≤ m) :
    (fun i => jet p m (x + (fun s => a s ^ N • v s)) i - jet p m x i -
      a i ^ N • jet (derivative p) m x i (v i)) =O[l] fun i => a i ^ (N*2) := by
  have hz := (isBigO_refl (fun s => a s ^ N) l).smul hv
  simp only [smul_eq_mul, mul_one] at hz
  simpa only [map_smul] using difference_bound hp ha hx hN hz hm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : Family ι X X} {v : ι → X}

theorem composed_perturbation (hp : BoundedCoeff l p)
    (hu : BoundedCoeff l u) (ha : Tendsto a l (𝓝 0)) (hx : x =O[l] a)
    {N m : ℕ} (hN : 0 < N) (hv : v =O[l] fun _ => (1:ℝ)) (hm : N*2 ≤ m)
    (hy : jet u m x =O[l] a) :
    let z := x + (fun s => a s ^ N • v s)
    (fun i => jet p m (z + jet u m z) i - jet p m (x + jet u m x) i -
      a i ^ N • jet (derivative p) m (x + jet u m x) i
        (v i + jet (derivative u) m x i (v i))) =O[l] fun i => a i ^ (N*2) := by
  intro z
  let L := fun i => v i + jet (derivative u) m x i (v i)
  let y := (x + jet u m x) + fun i => a i ^ N • L i
  have hd : (fun i => jet (derivative u) m x i (v i)) =O[l] fun _ => (1:ℝ) := by
    have hb : BoundedCoeff l (derivative u) := bounded_deriv hu
    simpa only [mul_one] using apply_bound (hb.jet_le (hx.trans_tendsto ha) m) hv
  have hL : L =O[l] fun _ => (1:ℝ) := hv.add hd
  have he : (fun i => (z + jet u m z) i - y i) =O[l] fun i => a i ^ (N*2) := by
    refine (perturbation hu ha hx hN hv hm).congr_left fun i => ?_
    simp only [y, z, L, Pi.add_apply, smul_add]
    abel
  have hz : Tendsto y l (𝓝 0) := by
    have ht := (isBigO_refl (fun i => a i ^ N) l).smul hL
    simp only [smul_eq_mul, mul_one] at ht
    simpa only [zero_add] using! ((hx.add hy).trans_tendsto ha).add
      (ht.trans_tendsto (show Tendsto (fun i => a i ^ N) l (𝓝 0) by
        simpa only [zero_pow hN.ne'] using ha.pow N))
  have hz' : Tendsto (z + jet u m z) l (𝓝 0) := by
    have ht := he.trans_tendsto (show Tendsto (fun i => a i ^ (N*2)) l (𝓝 0) by
      simpa only [zero_pow (by omega : N*2 ≠ 0)] using ha.pow (N*2))
    simpa only [sub_add_cancel, zero_add] using ht.add hz
  have hi := (hp.jet_sub m hz' hz).trans he
  have hj := perturbation hp ha (hx.add hy) hN hL hm
  refine (hi.add hj).congr_left fun i => ?_
  change jet p m (z + jet u m z) i - jet p m y i +
    (jet p m y i - jet p m (x + jet u m x) i - _) = _
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
