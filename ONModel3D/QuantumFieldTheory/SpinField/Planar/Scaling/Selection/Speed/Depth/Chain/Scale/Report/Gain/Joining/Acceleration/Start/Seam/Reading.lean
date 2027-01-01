module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Law

/-! Compute the exterior volume term at the true scalar and arbitrary exterior observations. The width can be chosen independently on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Seam

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology NNReal


open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

open Transfer (Pair)
open Transfer.Shell (Root)

variable {p : Root} {Y : Finset Site} {x : Site} {s : Flow.Sphere}
    {b : Pair F} {a₀ : Wide}

namespace Opposite

open Start.Passage (edge edgeUnit edge_input edge_price edgeMass edge_mass edgeMass_pos edgeCost edgeCost_pos)
open Transfer (Normal Map Place Kernel)
open Start.Contact (Setup)
variable {y : Point 2}

open Transfer (Vector Dual Values Reads Scalar localValue action)

def response (F : Frame κ) (T : Tuning κ) (b : Pair F) (W V : Values)
    (d : Vector F) (A : Dual F) (L : Table.Map ℕ) (p : Root) :=
  W (inner F b p) * ∫ y : Point 2, density F T b (p,y) *
    localValue F T W V d A L (outer F b p) (edge F T (sphere F p) y)

variable {z f : Table.Map Flow.Family} {W V : Values}

theorem read (h : Ample F T K) (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsMark p.2.2 p.2.1) (ha : a₀.val ≤ p.1.val) (b : Pair F)
    (hc : 1 ≤ c) (hz : Scalar F a₀ z c W) (hv : Reads F u r X false p.1 f c V)
    (d : Vector F) (A : Dual F) (L : Table.Map ℕ) :
    Slot.price F p.1.val p.2.2 *
      opposite F T b a₀ c z (action F T K a₀ hc z d A L) f p =
        Transfer.amount c p.2.2 * response F T b W V d A L p := by
  let D := action F T K a₀ hc z d A L
  change Transfer.price F false p.1 p.2.2 *
    (c * (scalar F b z p * average F T b a₀ (D f) p)) = _
  rw [average_eval h hs hw hm ha,response]
  simp only [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  by_cases hy : (p,y) ∈ domain F T b
  · have hD := Transfer.action_value (p := location F T b (p,y))
      hs hc (input h hs hw hm hy) ha hz hv d A L
    have hi : Transfer.price F true a₀ (inner F b p) * scalar F b z p =
        Transfer.amount c (inner F b p) * W (inner F b p) :=
      scalar_read hs.fit hs.templates hw hm b hz
    have hq := Transfer.price_pos F false p.1 p.2.2
    calc
      _ = c * (Transfer.price F true a₀ (inner F b p) * scalar F b z p) *
          (density F T b (p,y) *
            (Transfer.carry F false (location F T b (p,y)) * D f (location F T b (p,y)))) := by
              simp only [Opposite.cost]
              field_simp
      _ = _ := by
        unfold D
        rw [hi,hD,← price_split hs.fit hw hm b c]
        simp only [location]
        ring
  simp only [density,Set.indicator_of_notMem hy,zero_mul,mul_zero]

end Opposite

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
