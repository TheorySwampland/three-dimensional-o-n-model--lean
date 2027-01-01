module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Forward

/-! On the physical arc the full reverse insertion reads the original bulk integral, including the vacuum subtraction, refinements, split terms, and site-dependent exterior observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Transfer

open Filter MeasureTheory Set
open Letter.Period.Magnetic (N normal)
open scoped Topology

variable {P Q R : Type} [MeasurableSpace P] [MeasurableSpace Q] [MeasurableSpace R]

open Network.Flow.Room
open Support (Carrier Fiber)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {q : Flow.Sphere}
    {r u K c : ℝ} {w v : Flow.Family} {X : Finset Site} {a : Wide}

namespace RealArc

variable {G : Frame κ} {o : F.Tables} {g : G.Tables} {a₀ : Wide}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c a₀ o g x y)

variable {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (s : F.Solvable ι T d o W)

variable (hK : 0 ≤ K) (hc : 1 ≤ c) (v : ℝ → Fin d → ℝ)

open scoped NNReal
open Network.Volume (Space)
variable {b M t : ℝ} {θ : Wide} {R : ℝ≥0} {E : Set (Flow.Family × Space)}
    (h : Ample G T K) (hs : Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)

include h hs hb in
theorem bulk_law (t : ℝ) : Bulk.Law G T u r b a₀ (localKernel e s hc v K t) :=
  Bulk.law h hs hb hc a₀ _ _ _ _

include h hs hb in
theorem bulk_series (hv : AnalyticAt ℝ v 0) :
    ∃ M ≥ (1:ℝ), ∃ R > (0:ℝ≥0), ∀ᶠ t in 𝓝 (0:ℝ),
      ‖t‖ < (R:ℝ) ∧ Nonempty (Bulk.Expansion (localKernel e s hc v K) M R t) :=
  Bulk.arc (local_analytic e s hc v K hv) (bulk_law e s hc v h hs hb)

theorem bulk_reverse (ha : a₀.val ≤ a.val) (hw : a₀.val < θ.val) (hM : 1 ≤ M)
    (hR : 0 < R) (ht : ‖t‖ < (R:ℝ)) (hE : MeasurableSet E)
    (U : Bulk.Expansion (localKernel e s hc v K) M R t)
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (V : Site → Values)
    (hP : ∀ z, Slot.price G a.val z.2.val * P z = amount c z.2.val * V z.1 z.2.val) :
    let B := Bulk.bare hb hE U hR (bulk_law e s hc v h hs hb) hw hM X
    HasSum (fun k => (-t)^k * (Slot.price G a.val w.val * N.eval _ (B.run a k w) P))
      (amount c w.val * ∫ y' in Local.region r X,
        Bulk.display G T b r E (Start.Contact.raw F o a₀ x 0) V (column e s v 0)
          (matrix e s 0) (sampled (shrink s) a₀ x 0) w.val y') := by
  intro B
  have he := (Bulk.reverse hb hE U hR (bulk_law e s hc v h hs hb) hw hM ht ha w P).mul_left
    (Slot.price G a.val w.val)
  have hl := he.congr_fun (g := fun k => (-t)^k *
    (Slot.price G a.val w.val * N.eval _ (B.run a k w) P)) (fun k => mul_left_comm ..)
  convert hl using 1
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (Local.region_measurable r X)] with z hz
  exact (Bulk.display_at (E := E) h hs hb hc ha (sample_value e).self_of_nhds
    (column e s v 0) (matrix e s 0) (sampled (shrink s) a₀ x 0) w hz P V hP).symm

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
