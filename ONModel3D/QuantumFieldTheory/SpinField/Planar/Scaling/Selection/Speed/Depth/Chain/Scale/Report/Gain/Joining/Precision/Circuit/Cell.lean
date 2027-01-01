module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Totals

/-! Each normalized singleton input and every adjusted row converges in the topology used by the experiment. -/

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

open Filter
open scoped Topology
variable {ι : Type} {f : Filter ι} {d' : ι → Entries A F (r*(1/2+δ)) r}
    {P' : ι → Site → Word A m → Law A} {x' : ι → Bundle.Pair F u r}
    (hd : Tendsto d' f (𝓝 d)) (hx : Tendsto x' f (𝓝 x))
    (he : Continuous y.output) {Y : Finset Site}

include hd in
omit [Fintype A] in
theorem cell_limit (z : Site) :
    Tendsto (fun j => Parent.cell (d' j) z) f (𝓝 (Parent.cell d z)) := by
  exact tendsto_pi_nhds.mpr fun a => ((Bundle.home z).continuous.tendsto _).comp
    (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd {z}) (fun _ => a))

include hd in
omit [Fintype A] in
theorem inputs_limit (m : ℕ) (z : Site) :
    Tendsto (fun j => Parent.inputs l h m (d' j) z) f (𝓝 (Parent.inputs l h m d z)) := by
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a =>
    ((Parent.normalize l h).continuous.tendsto _).comp
      (tendsto_pi_nhds.mp (cell_limit d hd (Parent.address z i)) a)

include hd in
theorem change_limit (z : Site) (w : Word A m) (a : A) :
    Tendsto (fun j => y.edit.change p (Parent.inputs l h m (d' j) z) w a) f
      (𝓝 (y.edit.change p (Parent.inputs l h m d z) w a)) :=
  y.edit.limit p _ _ (fun i L => (L.continuous.tendsto _).comp
    (tendsto_pi_nhds.mp (inputs_limit l d hd m z) i)) w a

include hd in
theorem bare_limit :
    Tendsto (fun j => Parent.bare (d' j) p) f (𝓝 (Parent.bare d p)) := by
  refine tendsto_pi_nhds.mpr fun X => tendsto_pi_nhds.mpr fun a => ?_
  unfold Parent.bare
  exact tendsto_const_nhds.smul
    (tendsto_finsetSum _ fun i _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hd X) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
