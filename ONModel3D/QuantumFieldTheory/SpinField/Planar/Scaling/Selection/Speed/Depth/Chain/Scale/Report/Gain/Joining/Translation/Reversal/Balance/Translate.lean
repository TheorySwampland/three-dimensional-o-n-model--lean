module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Placed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Balance.Spread
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Scalar

/-! On the shell a missing address is transported under exactly the same shift as the original graph. The equality here holds on all positioned tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Finset
open scoped Classical Topology
open Network Network.Flow Network.Flow.Room MeasureTheory
open Acceleration.Start.Transfer
open Acceleration.Start.Transfer.RealArc (Stage Rates)
open Acceleration.Start
open scoped NNReal

variable {κ : Type} {F G : Frame κ} {T : Tuning κ} {a₀ θ : Wide}
    {r u K c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c a₀ o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {s : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {b t : ℝ} {M : Rates} {m₁ : ℝ}

variable (A : Seam.Full e s hK hc v u r M m₁ 0)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u) (hb : Bulk.Size G u r b)
    (hw : a₀.val < θ.val)


variable {X Y : Finset Site} {D : Set (Flow.Family × Network.Volume.Space)}

open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (unit)

open Precision.Seed (Bare)
open Acceleration.Support (Fiber)
set_option maxHeartbeats 800000
open Precision.Count (Connected)
variable {H : ℝ} (v₀ : ℝ)
open Filter Acceleration
open Precision.Seed.Bare (position measurable_position back restore centered)
open Acceleration.Support (slide)
open Calibration.Parent.Seed.Shell renaming shell → rim
open Scaling.Selection.Letter.Period.Magnetic.Placement (translate_price)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Mark.Tree (nodes)
variable {ι₀ : Type*} {l : Filter ι₀} [l.NeBot] {p : ι₀ → ℝ}
    (hp : Tendsto p l (𝓝[≠] 0)) (hδ : u+v₀ ≤ r)
    (ht : Translates (θ := θ) e s v u r b v₀ l p)
    {z : Site} {a : Wide}
local notation "P" => E A h hs hb hw v₀ MeasurableSet.univ

include hp ht hδ in
theorem balanced_shift (hz : Register.shift z X = Y) (hX : X.Nonempty)
    (ha : a₀.val ≤ a.val) (hd : a.val ≤ θ.val) (j : ℕ) (w : Fiber G u r X) :
    (P Y).balanced.run a j (slide hz w) =
      N.reindex (position hz) (measurable_position hz) ((P X).balanced.run a j w) := by
  apply N.ext
  intro f
  rw [N.eval_reindex]
  let f₀ := N.pre (position hz) (measurable_position hz) f
  let k := Slot.price G a.val w.val
  apply mul_left_cancel₀ (show k ≠ 0 from (Slot.price_pos ..).ne')
  symm
  have he : (rim X).image (z + ·) = rim Y :=
    (Calibration.Parent.Seed.Shell.shift hX z).trans (congrArg rim hz)
  refine spread_compare (add_right_injective z) he ((P X).run a j w)
    ((P Y).run a j (slide hz w)) f₀ f k k (fun i _ => ?_)
  have he₀ := ht hz a ha hd w (Bare.directed X i f₀) (Bare.directed Y (z+i) f) (by
    intro m hm y
    rw [Bare.directed_at,Bare.directed_at]
    unfold f₀
    rw [N.pre_apply]
    rcases report_shift hz hs.fit hb.spacing hδ w hm with h₁|⟨h₁,h₂⟩
    · simp only [h₁,show z + report G u v₀ r X m ∈ Y ↔ report G u v₀ r X m ∈ X
        from by rw [← hz]; exact Register.add_mem]
      split <;> rfl
    rw [ite_eq_right h₁,ite_eq_right h₂]
    rfl) (by
    intro i₀ hi y
    have ht₀ : z+i₀ ∈ Y := hz ▸ Register.add_mem.mpr hi
    rw [Bare.directed_at,Bare.directed_at,add_comm i₀,ite_eq_left hi,ite_eq_left ht₀]
    exact N.pre_apply ..)
  have hh := Trace.scalar_sample (c := 1) hp
    (reported_expands A h hs hb hw v₀ MeasurableSet.univ ha w (Bare.directed X i f₀))
    (reported_expands A h hs hb hw v₀ MeasurableSet.univ ha (slide hz w)
      (Bare.directed Y (z+i) f)) (by simpa only [zero_add,one_mul] using he₀) j
  have hx : Slot.price G a.val (slide hz w).val = Slot.price G a.val w.val :=
    translate_price (r • embed z) G a.val w.val
  rw [hx,one_mul] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
