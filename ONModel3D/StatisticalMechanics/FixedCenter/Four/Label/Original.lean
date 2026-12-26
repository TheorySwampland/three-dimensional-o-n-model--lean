module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Label.Retained
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Result
import Mathlib.Tactic

/-! The unmarked case uses the actual terminal likelihood on the active
column. The output innovation agrees with its source column in both cases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label

open MeasureTheory ProbabilityTheory Finset Filter Four.Stream
open Leaf (Side)
open Five.Angular (Flow)
open scoped Topology

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R A : ℝ}
variable {n : Flow (Side E)} {I : Finset E} {e : E} {ω x y : World N V E m}
variable [DecidableEq E] {i : Index E} {rev : Bool} {j : Fin m}
  {M : World N V E m → ℝ} {H : Snapshot N V E → ℝ}
variable [Fintype E] [Fintype V] [DecidableEq V]

theorem local_old (G : Graph N V E) (t : E → ℝ) (n : Flow (Side E))
    (x y : World N V E m) (hi : i.1.1.1 ∉ I) (a : Test rev j i C R A M H)
    (hΔ : 0 < Δ) (hm : (m:ℝ)*Δ ≤ b) (hb : b ≤ 1) (hR : 0 < R)
    (hsmall : b*C + 2*R ≤ 1/2) (hexp : Real.exp (Likelihood.L C K * (2*R)) ≤ 2) :
    Clip.Local rev j i R (Likelihood.L C K) A
      (fun W => density G Δ C K R t n I (x.1,W) y)
      (fun W => M (Fill.replaceWorld G I (x.1,W) y))
      (fun W => H (now (Fill.replaceWorld G I (x.1,W) y) (Innovation.node rev j))) x.2 := by
  refine local_retained G t n x y hi a hR ?_
  intro u hp
  obtain ⟨hcenter,hcount,hrest⟩ := retained hi hR hp
  exact ⟨Likelihood.measurable_slice G t n x.1 x.2 i Δ,
    Likelihood.slice_nonneg G t n x.1 x.2 i hΔ,
    Likelihood.compare G t n x.1 x.2 i hΔ hm hb hsmall hcenter hcount hrest hexp,
    Likelihood.shift G t n x.1 x.2 i hΔ hm hb hsmall hcenter hcount hrest rev j⟩

omit [Fintype E] [Fintype V] [DecidableEq V] in
theorem innovation_column (rev : Bool) (j : Fin m) (W : Mesh.Sample m (Index E))
    (i : Index E) :
    Mesh.innovation rev j W i = Mesh.innovation rev j (Clip.column W i) () := by
  simpa only [Clip.splice_column] using Clip.innovation_splice rev j W i (Clip.column W i)

omit [Fintype E] [Fintype V] in
theorem innovation_old (G : Graph N V E) (rev : Bool) (j : Fin m) (x y : World N V E m)
    (hi : i.1.1.1 ∉ I) :
    Mesh.innovation rev j (Fill.replaceWorld G I x y).2 i = Mesh.innovation rev j x.2 i := by
  rw [innovation_column,column_replace,ite_eq_right hi,← innovation_column]

omit [Fintype E] [Fintype V] in
theorem innovation_new (G : Graph N V E) (rev : Bool) (j : Fin m) (x y : World N V E m)
    (hi : i.1.1.1 ∈ I) :
    Mesh.innovation rev j (Fill.replaceWorld G I x y).2 i = Mesh.innovation rev j y.2 i := by
  rw [innovation_column,column_replace,ite_eq_left hi,← innovation_column]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Label
end
