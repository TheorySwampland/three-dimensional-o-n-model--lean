module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.End

/-! Aggregate per-point kernels into a single bounded row. Every leg is visited at most once, including when the diagram has no legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Network Network.Flow
open scoped Classical

variable {V G H : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {k l m n : ℕ}

namespace Contact

open QFTInfra.Foundation (Point radius)
open Network.Flow.Room
open Network.Volume (unitVolume unitVolume_pos)
open Support (Carrier Fiber)
open Letter.Period.Magnetic (N)
open Stress.Fixed.Construction.Mesh.Root (embed)

variable {κ : Type} {F : Frame κ} {T : Tuning κ} {w v : Flow.Family} {q : Flow.Sphere}
    {r u K ε : ℝ} {X Y : Finset Site} {a : Fin w.1} {η : Wide}

variable {C : ℝ}

structure PointRow (F : Frame κ) (u r : ℝ) (X : Finset Site) (C : ℝ) where
  run : ℕ → Fiber F u r X → N (Site × Fiber F u r X)
  test : ∀ m f, Measurable fun w => N.eval _ (run m w) f
  nonneg : 0 ≤ C
  bound : ∀ m w, IsPoint w.val m → ‖run m w‖ ≤ C
  located : ∀ m (w : Fiber F u r X), IsPoint w.val m →
    ∀ {Y : Finset Site}, Y ⊆ X → Carrier F u r Y w.val →
      ∀ f : Table.Map (Site × Fiber F u r X),
        (∀ x, x.1 ∈ X → Carrier F u r (insert x.1 Y) x.2.val → f x = 0) →
        N.eval _ (run m w) f = 0

theorem length_le (F : Frame κ) (X : Finset Site) (w : Flow.Family) :
    (w.1:ℝ) ≤ Local.budget F X w := by
  have hg : 0 ≤ gapRate F.ratio.val * gaps w.2 2 :=
    mul_nonneg (gapRate_pos _).le (Volume.nonneg ..)
  rw [Local.budget,Slot.size]
  linarith only [hg,Nat.cast_nonneg X.card (α := ℝ),Nat.cast_nonneg (count w.2) (α := ℝ)]

namespace PointRow

variable (p : PointRow F u r X C)

def step (m : ℕ) (w : Fiber F u r X) :=
  if IsPoint w.val m then p.run m w else 0

theorem step_test (m : ℕ) (f : Table.Map (Site × Fiber F u r X)) :
    Measurable (fun w => N.eval _ (p.step m w) f) := by
  have he (w : Fiber F u r X) : N.eval _ (p.step m w) f =
      if IsPoint w.val m then N.eval _ (p.run m w) f else 0 := by
    unfold step
    split
    · rfl
    rw [map_zero,_root_.zero_apply]
  simp only [he]
  exact Measurable.ite (measurable_subtypeVal (measurableSet_isPoint m))
    (p.test m f) measurable_const

def all (w : Fiber F u r X) := ∑ m ∈ Finset.range w.val.1, p.step m w

theorem eval_all (w : Fiber F u r X) (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ (p.all w) f = ∑ m ∈ Finset.range w.val.1, N.eval _ (p.step m w) f :=
  map_sum ((ContinuousLinearMap.apply ℝ ℝ f).comp (N.eval _)) _ _

set_option maxHeartbeats 800000 in
def row : Local.Row F u r X C where
  run := p.all
  test f := by
    simp only [eval_all]
    have h : Measurable fun t : Fiber F u r X × ℕ =>
        ∑ m ∈ Finset.range t.2, N.eval _ (p.step m t.1) f :=
      measurable_from_prod_countable_left fun n => by
        change Measurable (fun x : Fiber F u r X => ∑ m ∈ Finset.range n, N.eval _ (p.step m x) f)
        exact Finset.measurable_fun_sum (Finset.range n) fun i _ =>
          p.step_test i f
    have hm : Measurable (fun x : Fiber F u r X => x.val.1) :=
      measurable_length.comp measurable_subtypeVal
    simpa only [Function.comp_def,id_eq] using! h.comp (measurable_id.prodMk hm)
  nonneg := p.nonneg
  bound w := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C)
      fun m _ => ?_).trans ?_)
    · unfold step
      split
      · exact p.bound m w ‹_›
      rw [norm_zero]; exact p.nonneg
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (length_le ..) p.nonneg
  located m _ hy hw f hf := by
    rw [eval_all]
    refine Finset.sum_eq_zero fun i _ => ?_
    unfold step
    split
    · exact p.located i m ‹_› hy hw f hf
    rw [map_zero,_root_.zero_apply]

end PointRow

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
