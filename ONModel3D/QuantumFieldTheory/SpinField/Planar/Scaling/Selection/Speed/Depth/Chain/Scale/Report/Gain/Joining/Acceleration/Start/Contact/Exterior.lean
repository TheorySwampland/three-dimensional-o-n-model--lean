module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transfer.Value

/-! A contact changes the observation in the registered cell. Keep that observation arbitrary while cancelling the charge for the new marks. -/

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

open Filter
open scoped Topology

variable {o : F.Tables} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {d : ℕ} (M : Motor F T d o)
    {G : Frame κ} {c t : ℝ} {θ : Wide} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c θ o g x y) (v : ℝ → Fin d → ℝ)

def exterior (W : Flow.Family → ℝ) (V : Site → Flow.Family → ℝ) (v : Fin d → ℝ)
    (b : End F) (j : Fin d) (L : ℕ → Site) (w : Flow.Family) :=
  ∑' n : ℕ, ∑ m ∈ Finset.range w.1, if IsPoint w m then
    sign b * F.ratio.val^n * (v j * (coefficient M b).form W (n,(entry m w).2.2,j)) *
      V (L m) (output F T b n (entry m w)) else 0

theorem exterior_read (p : Setup G T u) (hc : 1 ≤ c) (i : Key G d) (a : Wide)
    (w : Fiber G u r X) (t : ℝ)
    (h : ∀ n j, drive M e v i t (n,j,i.2) =
      v t i.2 * (coefficient M (move e.ends i.1)).form (raw F o θ x t) (n,j,i.2))
    (f : Table.Map (Site × Fiber G u r X))
    (V : Site → Flow.Family → ℝ)
    (hf : ∀ z, Slot.price G a.val z.2.val * f z = Start.Transfer.amount c z.2.val * V z.1 z.2.val) :
    Slot.price G a.val w.val * N.eval _
      (((p.correction i.1 i.2 a (drive M e v i t) le_rfl X r).discount hc).run w) f =
        Start.Transfer.amount c w.val * exterior M (raw F o θ x t) V (v t) (move e.ends i.1) i.2
          (fun m => cell G u r X (leg w.val m)) w.val := by
  rw [p.charged i.1 i.2 a _ le_rfl hc w f (fun z => Calibration.High.weight c (V z)) hf,
    exterior,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split
  · rename_i hm
    have hh := p.depth i.1 n w hm
    rw [Local.Row.depth,Local.Row.depth,(p.support i.1 n w hm w.property).2.1] at hh
    rw [scalar_move e.period e.long e.ends,mul_right_comm,Local.new_marks e.positive _ hh,
      output_move e.period e.long e.ends,scalar,h,Start.Transfer.amount]
    ring
  exact (mul_zero _).symm

theorem exterior_const (W : Flow.Family → ℝ) (v : Fin d → ℝ)
    (b : End F) (j : Fin d) (L : ℕ → Site) (w : Flow.Family) :
    exterior M W (fun _ => W) v b j L w = response M W v b j w := by
  rfl

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
