module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Press
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Flat

/-! Only the fixed test has a diagonal cost that may grow while the
two weak windows shrink. A curried limit keeps that cost fixed until
the vanishing minor has been used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Filter
open Estimate (Pair)
open Window (Patch Bounded)
open Weak (End)
open scoped Topology

variable {μ : FieldLaw 2} {X Y T : Pair} {Δ H M : ℝ} {K : Label H → Label H → ℝ}

def Report (K : Label H → Label H → ℝ) (i j : Option End) (X Y : Pair) (a : ℝ) : Prop :=
  Tendsto (fun x : Patch H × Patch H => K (i,x.1) (j,x.2))
    ((press H X) ×ˢ (press H Y)) (𝓝 a)

variable {i j : Option End} {a b c m n : ℝ}

theorem Report.symm (hk : Bounded (charge μ Δ H M) K) (hx : Room H X) (hy : Room H Y)
    (ha : Report K i j X Y a) (hb : Report K j i Y X b) : a = b := by
  have := press_ne hx
  have := press_ne hy
  exact tendsto_nhds_unique_of_eventuallyEq ha (Tendsto.comp hb tendsto_prod_swap)
    (Eventually.of_forall fun z => hk.symm (i,z.1) (j,z.2))

theorem Report.diag (ha : Report K i i X X a) :
    Tendsto (fun w : Patch H => K (i,w) (i,w)) (press H X) (𝓝 a) :=
  Tendsto.comp ha (tendsto_id.prodMk tendsto_id)

theorem Report.project (hk : Bounded (charge μ Δ H M) K)
    (hx : Room H X) (hy : Room H Y) (ht : Room H T)
    (ha : Report K i i X X a) (hb : Report K j j Y Y b) (hc : Report K i j X Y c)
    (hm : Report K none i T X m) (hn : Report K none j T Y n)
    (he : a*b = c^2) : m*b = n*c := by
  have := press_ne hx
  have := press_ne hy
  have := press_ne ht
  exact flat hk (fun u => (i,u)) (fun v => (j,v)) (fun w => (none,w))
    ha.diag hb.diag hc hm hn he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
end
