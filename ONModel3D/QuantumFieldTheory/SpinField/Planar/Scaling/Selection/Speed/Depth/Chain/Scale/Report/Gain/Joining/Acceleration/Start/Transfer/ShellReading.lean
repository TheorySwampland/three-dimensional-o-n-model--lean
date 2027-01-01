module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Displacement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Base

/-! Read a registered shell at each admissible evaluation parameter in the interval of convergence. -/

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

open scoped NNReal

variable {M t : ℝ} {R : ℝ≥0} {θ : Wide}

theorem shell_read (h : Ample G T K) (hs : Start.Contact.Setup G T u)
    (a : Wide) (ha : a₀.val ≤ a.val) (hw : a₀.val < θ.val) (hM : 1 ≤ M)
    (hR : 0 < R) (z : ℝ) (ht : ‖z‖ < (R:ℝ))
    (hz : Scalar G a₀ (sample G g a₀ y (t+z)) c (Start.Contact.raw F o a₀ x (t+z))) (E : Shell.Expansion (shellKernel e s hK hc v) M R t)
    (w : Fiber G u r X) (P : Table.Map (Site × Fiber G u r X))
    (V : Site → Values)
    (hP : ∀ z, Slot.price G a.val z.2.val * P z = amount c z.2.val * V z.1 z.2.val) :
    let B := Shell.bare E hR (shell_law e s hK hc v h hs) hw hM X (r := r)
    HasSum (fun k => z^k * (Slot.price G a.val w.val * N.eval _ (B.run a k w) P))
      (amount c w.val * ∑ m ∈ Finset.range w.val.1, if IsPoint w.val m then
        Shell.raw G T (Start.Contact.raw F o a₀ x (t+z)) (V (Shell.mark m w))
          (column e s v (t+z)) (matrix e s (t+z)) (sampled (shrink s) a₀ x (t+z))
          (sampled (shell s) a₀ x (t+z)) (a,m,w.val) else 0) := by
  intro B
  have he := (Shell.translate E hR (shell_law e s hK hc v h hs) hw hM z ht ha w P).mul_left
    (Slot.price G a.val w.val)
  rw [Finset.mul_sum] at he ⊢
  have hb (m : ℕ) : Reads G u r X false a (Shell.test P (Shell.mark m w)) c (V (Shell.mark m w)) := by
    intro q hq
    exact (congrArg (Slot.price G a.val q * ·)
      (Shell.test_eq P (Shell.mark m w) hq)).trans (hP (Shell.mark m w,⟨q,hq⟩))
  have hl := he.congr_fun (g := fun k => z^k *
    (Slot.price G a.val w.val * N.eval _ (B.run a k w) P)) (fun k => mul_left_comm ..)
  convert hl using 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · exact (Shell.recover (p := (a,i,w.val)) h hs hK hc w.property ‹_› ha hz
      (hb i) (column e s v (t+z)) (matrix e s (t+z)) (sampled (shrink s) a₀ x (t+z))
      (sampled (shell s) a₀ x (t+z))).symm
  rw [mul_zero,mul_zero]

end RealArc

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
