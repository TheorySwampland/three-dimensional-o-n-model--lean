module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Contact.Drive

/-! On a physical output test the discount exactly cancels every new mark. Only the old word's price remains. -/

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

variable {o : F.Tables} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
  {d : ℕ} (M : Motor F T d o)

open Filter
open scoped Topology

variable {G : Frame κ} {c : ℝ} {θ : Wide} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    (e : Local.Repricing F G c θ o g x y) (v : ℝ → Fin d → ℝ)

def raw (F : Frame κ) (o : F.Tables) (θ : Wide)
    (x : ℝ → Table.Map F.Tone) (t : ℝ) : Flow.Family → ℝ :=
  value F.cost F.period_pos (F.put o θ.width (x t)) θ.width

def termAt (W : Flow.Family → ℝ) (v : Fin d → ℝ)
    (b : End F) (j : Fin d) (w : Flow.Family) (n m : ℕ) :=
  sign b * F.ratio.val^n *
    (v j * (coefficient M b).form W (n,(entry m w).2.2,j)) *
      W (output F T b n (entry m w))

def response (W : Flow.Family → ℝ) (v : Fin d → ℝ)
    (b : End F) (j : Fin d) (w : Flow.Family) :=
  ∑' n : ℕ, ∑ m ∈ Finset.range w.1, if IsPoint w m then termAt M W v b j w n m else 0

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem price_transfer (p : Setup G T u) (i : Key G d)
    (w : Fiber G u r X) (hm : IsPoint w.val m) (n : ℕ) (t : ℝ) :
    (c⁻¹)^n * raw G g θ y t (output G T i.1 n (entry m w.val)) =
      c^(count w.val.2) * raw F o θ x t
        (output F T (move e.ends i.1) n (entry m w.val)) := by
  have hh := p.depth i.1 n w hm
  rw [Local.Row.depth,Local.Row.depth,(p.support i.1 n w hm w.property).2.1] at hh
  rw [raw,e.read,Local.new_marks e.positive _ hh,output_move e.period e.long e.ends]
  rfl

theorem correction_read (p : Setup G T u) (hc : 1 ≤ c) (i : Key G d) (a : Wide)
    (w : Fiber G u r X) (t : ℝ)
    (h : ∀ n j, drive M e v i t (n,j,i.2) =
      v t i.2 * (coefficient M (move e.ends i.1)).form (raw F o θ x t) (n,j,i.2))
    (f : Table.Map (Site × Fiber G u r X))
    (hf : ∀ z, Slot.price G a.val z.2.val * f z = raw G g θ y t z.2.val) :
    Slot.price G a.val w.val * N.eval _
      (((p.correction i.1 i.2 a (drive M e v i t) le_rfl X r).discount hc).run w) f =
        c^(count w.val.2) * response M (raw F o θ x t) (v t) (move e.ends i.1) i.2 w.val := by
  rw [p.charged i.1 i.2 a _ le_rfl hc w f (fun _ => raw G g θ y t) hf,
    response,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split
  · rename_i hm
    rw [scalar_move e.period e.long e.ends,mul_right_comm,price_transfer e p i w hm n t,
      scalar,h,termAt]
    ring
  exact (mul_zero _).symm

end Contact

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
