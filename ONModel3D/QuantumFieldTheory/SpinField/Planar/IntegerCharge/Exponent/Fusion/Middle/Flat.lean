module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Minor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Iterate

/-! A vanishing two-vector Gram determinant forces the mixed minor
with a third vector to vanish as well. Keep the third vector fixed
in the inner limit, so its norm need not be uniformly bounded. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Filter
open Window (Bounded)
open scoped Topology

theorem flat {J L N : Type} {a : Filter J} {b : Filter L} {c : Filter N}
    [a.NeBot] [b.NeBot] [c.NeBot] {I : Type} {d : I → ℝ} {K : I → I → ℝ} (hk : Bounded d K)
    (x : J → I) (y : L → I) (w : N → I) {u v r m n : ℝ}
    (hu : Tendsto (fun i => K (x i) (x i)) a (𝓝 u))
    (hv : Tendsto (fun i => K (y i) (y i)) b (𝓝 v))
    (hr : Tendsto (fun i : J × L => K (x i.1) (y i.2)) (a ×ˢ b) (𝓝 r))
    (hm : Tendsto (fun i : N × J => K (w i.1) (x i.2)) (c ×ˢ a) (𝓝 m))
    (hn : Tendsto (fun i : N × L => K (w i.1) (y i.2)) (c ×ˢ b) (𝓝 n))
    (he : u * v = r^2) : m * v = n * r := by
  let f (k : N) (i : J × L) :=
    (K (w k) (x i.1) * K (y i.2) (y i.2) - K (w k) (y i.2) * K (x i.1) (y i.2))^2
  have hy := hv.comp (tendsto_snd (f := a))
  have hf (k : N) : Tendsto (f k) (a ×ˢ b) (𝓝 0) := by
    have hd := ((hu.comp tendsto_fst).mul hy).sub (hr.pow 2)
    have ht := (hy.const_mul (K (w k) (w k))).mul hd
    rw [he, sub_self, mul_zero] at ht
    exact tendsto_const_nhds.squeeze ht (fun _ => sq_nonneg _)
      (fun i => minor hk (x i.1) (y i.2) (w k))
  have hp : Tendsto Prod.snd (c ×ˢ (a ×ˢ b)) (a ×ˢ b) := tendsto_snd
  have h₁ := hm.comp (tendsto_fst.prodMk (tendsto_fst.comp hp))
  have h₂ := hn.comp (tendsto_fst.prodMk (tendsto_snd.comp hp))
  have ht := ((h₁.mul (hy.comp hp)).sub (h₂.mul (hr.comp hp))).pow 2
  have h₀ := Weak.recover (f := f) (g := fun _ => 0)
    (ht.mono_left curry_le_prod) (Eventually.of_forall hf)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (tendsto_nhds_unique h₀ tendsto_const_nhds))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
