module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Domain

/-! Charge the inserted ball and the inner capped diagram together against the original price at the mark. -/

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

def location (F : Frame κ) (T : Tuning κ) (b : Pair F) (z : Root × Point 2) : Place :=
  (z.1.1,outer F b z.1,edge F T (sphere F z.1) z.2)

theorem measurable_location (F : Frame κ) (T : Tuning κ) (b : Pair F) :
    Measurable (location F T b) :=
  (measurable_fst.comp measurable_fst).prodMk
    (((measurable_outer ..).comp measurable_fst).prodMk
      ((Passage.measurable_edge F T).comp
        (((measurable_sphere F).comp measurable_fst).prodMk measurable_snd)))

def cost (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) (z : Root × Point 2) :=
  Transfer.carry F false (location F T b z) * Transfer.price F true a₀ (inner F b z.1) /
    Transfer.price F false z.1.1 z.1.2.2

theorem measurable_cost (F : Frame κ) (T : Tuning κ) (b : Pair F) (a₀ : Wide) :
    Measurable (cost F T b a₀) :=
  (((Transfer.measurable_carry ..).comp (measurable_location ..)).mul
    (Transfer.price_meas F true measurable_const ((measurable_inner ..).comp measurable_fst))).div
    (Transfer.price_meas F false (measurable_fst.comp measurable_fst)
      ((measurable_snd.comp measurable_snd).comp measurable_fst))

variable (h : Ample F T K) (hs : Setup F T u) (hw : Carrier F u r X p.2.2)
    (hm : IsMark p.2.2 p.2.1) (hy : (p,y) ∈ domain F T b)

include h hs hw hm hy

theorem input :
    Passage.SiteInput F T K u r X (outer F b p) (edge F T (sphere F p) y) := by
  obtain ⟨i,hi⟩ := cut_at hs.fit hw.1 hm
  obtain ⟨hx,hj⟩ := registration hs.fit hw hm
  exact edge_input h hs.fit hs.templates hw hi hj hx hy

theorem bound (ha : a₀.val ≤ p.1.val) :
    |cost F T b a₀ (p,y)| ≤ edgeCost F T := by
  rw [cost,abs_of_pos (div_pos (mul_pos (Transfer.carry_pos ..) (Transfer.price_pos ..))
    (Transfer.price_pos ..)),div_le_iff₀ (Transfer.price_pos ..)]
  obtain ⟨i,hi⟩ := cut_at hs.fit hw.1 hm
  have hj := (registration hs.fit hw hm).2
  exact (mul_le_mul_of_nonneg_left (Transfer.mono F ha _) (Transfer.carry_pos ..).le).trans
    (edge_price h hs.fit hi hj hs.small hy b.1 p.1)

end Opposite

end Seam

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
