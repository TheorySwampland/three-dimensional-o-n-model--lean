module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Definition
import Mathlib.Tactic.NormNum

/-! The two ordinary charts use a fixed outer width and its half.
The loss estimate also covers the longer and the repriced frames,
even when the latter have a different cutoff dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Letter.Period.Magnetic.Placement (loss)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

structure CutWidths (a : ℕ) (σ : ℝ) where
  outer : Flow.Wide
  inner : Flow.Wide
  positive : 0 < outer.val
  small : outer.val ≤ 1/10
  half : inner.val = outer.val*(1/2)
  strict : inner.val < outer.val
  wider : outer.val < 2*outer.val
  budget : 2*outer.val + 2*outer.val ≤ 1
  pays : ∀ {ι : Type} (G : Flow.Frame ι), ((3^a:ℕ):ℝ) ≤ G.ratio.val → loss G outer.val ≤ σ

namespace CutWidths

variable {a : ℕ} {σ : ℝ} (w : CutWidths a σ) {κ : Type} {F : Flow.Frame κ}

theorem base (h : F.ratio.val = ((3^a:ℕ):ℝ)) :
    loss F w.outer.val ≤ σ := w.pays F h.ge

theorem grade {m k : ℕ} (hk : 0 < k) (hp : width m = (3^a)^k)
    (h : F.period = (width m:ℝ)) : loss F w.outer.val ≤ σ := by
  have hb : (1:ℝ) ≤ ((3^a:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact one_le_pow₀ (by norm_num)
  have hm : ((3^a:ℕ):ℝ) ≤ F.period := by
    rw [h,hp,Nat.cast_pow (3^a) k]
    exact le_self_pow₀ hb hk.ne'
  refine w.pays F (hm.trans ?_)
  change F.period ≤ F.period ^ F.long
  exact le_self_pow₀ (hb.trans hm) F.long_pos

end CutWidths

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
