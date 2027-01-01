module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Change

/-! Apply the corrected rule to the actual unmarked trajectory and account for every selected parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration Calibration
open Slot (Mass Room)
open Letter.Period.Magnetic.Report (zone)
open Cluster (Scheme)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open Meet.Terminal (rule)
open Recovery.Letter (Word)
open Parent (Entries Length)
open Turn
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r H δ γ t C J q R Z K₁ T : ℝ}
    {η : Wide} {m a : ℕ} (g : Scheme F u r H δ m a) (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (pad : A) (x : Bundle.Pair F u r)
    (M : Finset Site) (P : Site → Word A m → Law A) {S S' : Finset (Finset Site)}

def step (q : ℝ) (S : Finset (Finset Site)) : Entries A F (r*(1/2+δ)) r :=
  next g η (zone m t) pad P (fun _ => rule hc 0) l.edge l.small l.lattice d U M x
    (fun Y => Law.array (fun _ : ↥Y => p)) (Parent.linear g l y p d pad x q) q S

theorem step_sum {Y : Finset Site} (hs : Draw.Covers m H Y S) (q : ℝ) :
    Bundle.extend F r g.room Y (∑ c, step g l y p d pad x M P q S Y c) =
      ∑ i : ↥(Draw.choices m H S Y), Draw.selected g η q x i := by
  refine extension g η (zone m t) pad P (fun _ => rule hc 0) l.edge l.small l.lattice d U M x
    _ (Parent.linear g l y p d pad x q) q hs (Parent.linear_zero g l y p d pad x) ?_
  intro z _
  exact Parent.linear_sum g l y p d z pad x

theorem step_transfer (hd : Controlled l y p d M P)
    (hy : C = Parent.fraction l η * R) (hq : 1 ≤ q) (hx : Raise.Tracks g d x S q T)
    (hz : ∀ z, {z} ∉ S → d {z} = 0) (hu : Activity.size U ≤ K₁)
    (hm : ∀ Y ∈ S', Y ⊆ M) (he : ‖x‖ ≤ Z) (W : ℝ) :
    Transfer m H (bound F η r K₁ (allowance l η A J) T a m) R
      (Parent.fee F η r (zone m t) U a) q W Z S S' d (step g l y p d pad x M P q S) := by
  refine transfer g η (zone m t) pad P (fun _ => rule hc 0) l.edge l.small l.lattice d U M
    (one_pos.trans_le hq) hu (allowance_nonneg l y) x _ (Parent.linear g l y p d pad x q)
    hm hx (fun _ _ => Parent.linear_zero g l y p d pad x) ?_ ?_
  · intro s hs _ ha Y _ hY
    exact Parent.linear_bound g l y p d pad x ha hs hz hq he hx.sum hy hY
  exact fun _ hs _ ha => hd.bound ha hs hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
