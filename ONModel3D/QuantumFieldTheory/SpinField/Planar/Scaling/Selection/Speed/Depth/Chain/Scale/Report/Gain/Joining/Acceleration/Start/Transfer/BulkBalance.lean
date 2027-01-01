module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.BulkKernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Balance

/-! The registered bulk action has the same price transport as the shell action. The calculation is pointwise in the location, before restricting to the selected region. -/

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

namespace Bulk

open Network.Volume (Space)
open Local (tone cap site region)
open Start.Contact (Setup)

variable {b : ℝ} {y : Space}

open scoped NNReal

variable {x : ℝ → Kernel} {s : ℝ≥0} {t : ℝ} {θ a₀ : Wide}
    {E : Set (Flow.Family × Space)}

open Precision.Seed (Bare)

variable (hb : Size F u r b) (hE : MeasurableSet E) (e : Expansion x K s t)
    (hs : 0 < s) (h : ∀ y, Law F T u r b a₀ (x y))
    (hw : a₀.val < θ.val) (hK : 1 ≤ K)

theorem kernel_balance {a a' : Wide} (ha : a₀.val ≤ a.val) (ha' : a₀.val ≤ a'.val)
    (n : ℕ) (w : Fiber F u r X) (f g : Table.Map (Site × Fiber F u r X))
    (he : ∀ y, Slot.price F a.val y.2.val * f y = Slot.price F a'.val y.2.val * g y) :
    Slot.price F a.val w.val * N.eval _ ((bare hb hE e hs h hw hK X).run a n w) f =
      Slot.price F a'.val w.val * N.eval _ ((bare hb hE e hs h hw hK X).run a' n w) g := by
  rw [kernel_eval hb hE e hs h hw hK ha,kernel_eval hb hE e hs h hw hK ha',
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (μ := volume) (Local.region_measurable r X)] with y hy
  by_cases hd : (w.val,y) ∈ domain F T ∩ E
  · have hx : insert (site r y) X ⊆ X :=
      Finset.insert_subset (show site r y ∈ X from hy) (Finset.Subset.refl _)
    have hh := (law_coeff e hs h n).agree w.property hd.1 ha ha' (Shell.test f (site r y))
      (Shell.test g (site r y)) (fun v hv => Shell.test_balance he _ v (hv.enlarge le_rfl hx))
    dsimp only [weight,placed]
    rw [indicator_of_mem hd,indicator_of_mem hd]
    have hp := Slot.price_pos F a.val w.val
    have hp' := Slot.price_pos F a'.val w.val
    dsimp only
    field_simp
    rw [mul_assoc (mass ..),mul_assoc (mass ..)]
    exact congrArg (mass F T b w.val y * ·) hh
  simp only [weight,indicator_of_notMem hd,zero_mul,mul_zero]

end Bulk

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
