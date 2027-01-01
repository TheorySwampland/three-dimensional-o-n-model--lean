module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Forward

/-! At the original center the weighted shell rows read the original scalar system, with the velocity-dependent shell coefficient and no residual mark factors. -/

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
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} (s : F.Solvable ι T d o W)

variable (hK : 0 ≤ K) (hc : 1 ≤ c) (v : ℝ → Fin d → ℝ)

variable {p : Shell.Root} {f : Table.Map Flow.Family} {V : Values}

theorem shell_base (h : Ample G T K) (hs : Start.Contact.Setup G T u)
    (hw : Carrier G u r X p.2.2) (hm : IsPoint p.2.2 p.2.1)
    (ha : a₀.val ≤ p.1.val) (hv : Reads G u r X false p.1 f c V) :
    price G false p.1 p.2.2 * shellKernel e s hK hc v 0 f p =
      amount c p.2.2 * Shell.raw G T (Start.Contact.raw F o a₀ x 0) V
        (column e s v 0) (matrix e s 0) (sampled (shrink s) a₀ x 0)
        (sampled (shell s) a₀ x 0) p :=
  Shell.recover h hs hK hc hw hm ha (sample_value e).self_of_nhds hv _ _ _ _

open scoped NNReal

variable {M t : ℝ} {R : ℝ≥0} {θ : Wide}

theorem reverse (h : Ample G T K) (hs : Start.Contact.Setup G T u)
    (a : Wide) (ha : a₀.val ≤ a.val) (hw : a₀.val < θ.val) (hM : 1 ≤ M)
    (hR : 0 < R) (ht : ‖t‖ < (R:ℝ)) (E : Shell.Expansion (shellKernel e s hK hc v) M R t)
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (V : Site → Values)
    (hP : ∀ z, Slot.price G a.val z.2.val * P z = amount c z.2.val * V z.1 z.2.val) :
    let B := Shell.bare E hR (shell_law e s hK hc v h hs) hw hM X (r := r)
    HasSum (fun k => (-t)^k * (Slot.price G a.val w.val * N.eval _ (B.run a k w) P))
      (amount c w.val * ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        Shell.raw G T (Start.Contact.raw F o a₀ x 0) (V (Shell.mark m w))
          (column e s v 0) (matrix e s 0) (sampled (shrink s) a₀ x 0)
          (sampled (shell s) a₀ x 0) (a,m,w.val) else 0) := by
  intro B
  have he := (Shell.reverse E hR (shell_law e s hK hc v h hs) hw hM ht ha w P).mul_left
    (Slot.price G a.val w.val)
  rw [Finset.mul_sum] at he ⊢
  have hb (m : ℕ) : Reads G u r X false a (Shell.test P (Shell.mark m w)) c (V (Shell.mark m w)) := by
    intro q hq
    exact (congrArg (Slot.price G a.val q * ·)
      (Shell.test_eq P (Shell.mark m w) hq)).trans (hP (Shell.mark m w,⟨q,hq⟩))
  have hl := he.congr_fun (g := fun k => (-t)^k *
    (Slot.price G a.val w.val * N.eval _ (B.run a k w) P)) (fun k => mul_left_comm ..)
  convert hl using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact (shell_base (p := (a,i,w.val)) e s hK hc v h hs w.property ‹_› ha (hb i)).symm
  rw [mul_zero,mul_zero]

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
