module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Insert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Pulse
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Cycle.Mark.Read

/-! # From the reflected trace to the open displacement operator -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

open Matrix
open scoped ComplexOrder Matrix


open Filter
open scoped Matrix.Norms.L2Operator

/-- The actual frequency experiment on two bounded cells with a
positive transfer ratio. The estimate includes both orders at zero. -/
theorem displacement_gain (j k l m L : ℕ) (hm : 0 < m) (hL : 100*m < L) :
    let s := 2*2^j
    let h := 4*L-1
    let p := 2*L-1
    ∀ᶠ n in atTop, ∀ (X Y : Matrix (State n s k l) (State n s k l) ℂ)
      (F G : Local (Angular.Bits n) k l), represents X F → represents Y G →
      let K := Flat.layer n (period s k) (period s l)
      let T := toEuclideanCLM (𝕜 := ℂ) (n := State n s k l)
      (∀ u v, ratio K X u v * ratio K Y u v = ratio K (X*Y) u v) →
      (∀ u v, ratio K Y u v * ratio K X u v = ratio K (Y*X) u v) →
      ∀ odd : Bool,
      ‖(small (signal odd m (shot h p F G))).trace‖ ≤ Real.exp (price h k l - 16*m) →
      ‖Frequency.displaced (T K ^ 2) (T X) (T Y) odd m L * T K‖ ≤
        ‖K‖^(4*L+1) * Real.exp (-(m:ℝ)) := by
  let s := 2*2^j
  let h := 4*L-1
  let p := 2*L-1
  dsimp only
  filter_upwards [critical_local j k l h (Nat.cast_pos.mpr hm)] with n hn X Y F G hx hy hxy hyx odd hs
  let K := Flat.layer n (period s k) (period s l)
  let T := toEuclideanCLM (𝕜 := ℂ) (n := State n s k l)
  have hk (x y) : K x y ≠ 0 := Kernel.complexTransfer_ne_zero _ _ _ _ _ _
  have he := probe_displaced K X Y hk hxy hyx odd m L hL
  have hq := read_probe odd m h p hx hy
  have hv := (hq.trans (mul_le_mul_of_nonneg_left
    (hn (signal odd m (shot h p F G)) hs) (norm_nonneg _)))
  dsimp only at he
  change ‖Frequency.displaced (T K ^ 2) (T X) (T Y) odd m L * T K‖ ≤ _
  rw [← he,l2_opNorm_toEuclideanCLM]
  refine hv.trans_eq ?_
  have hh : h+1 = 4*L := by unfold h; omega
  rw [hh,← mul_assoc,← pow_succ']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess
end
