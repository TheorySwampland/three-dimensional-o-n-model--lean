module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Cell

/-! Pass the same local limit through both the centered response and the old-rule magnetic contribution. -/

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


include hd he in
theorem response_limit (z : Site) :
    Tendsto (fun j => Parent.response l y p (d' j) z) f (𝓝 (Parent.response l y p d z)) := by
  have hi := inputs_limit (h := h) l d hd m z
  have hm : Tendsto (fun j => Symmetry.based p (Parent.inputs l h m (d' j) z)) f
      (𝓝 (Symmetry.based p (Parent.inputs l h m d z))) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => ?_
    have hj := tendsto_pi_nhds.mp hi i
    exact (tendsto_pi_nhds.mp hj a).sub (tendsto_const_nhds.smul
      (tendsto_finsetSum _ fun c _ => tendsto_pi_nhds.mp hj c))
  have ho := (he.tendsto _).comp hm
  exact tendsto_pi_nhds.mpr fun a => ((Parent.place r z).continuous.tendsto _).comp
    (((Parent.narrow l h).continuous.tendsto _).comp (tendsto_pi_nhds.mp ho a))

open Letter.Period.Magnetic.Packing (Grid)

include hd in
theorem old_limit (η : Wide) (z : Site) (S : Finset (Grid m)) (i : Grid m)
    (K : Word A m → Law A) :
    Tendsto (fun j => Parent.old g l η z S i (d' j) U pad K) f
      (𝓝 (Parent.old g l η z S i d U pad K)) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_finsetSum _ fun z' _ => ?_
  exact tendsto_const_nhds.smul
    (tendsto_fixed_raw g η (Parent.packet g z i).1 l.edge (Parent.disjoint z S i)
      l.small l.lattice (Parent.covers z S i) d U hd (Cluster.child_output z i).subset z')

include hx in
omit [Fintype A] in
theorem single_limit (η : Wide) (z : Site) (i : Grid m) (q : ℝ) :
    Tendsto (fun j => Parent.part g η z i q (x' j)) f (𝓝 (Parent.part g η z i q x)) := by
  have hu (D : Finset (Finset Site)) (hc : Register.Cluster m H D)
      (Y : Finset Site) (hy : Register.output m D = Y) :
      Tendsto (fun j => Raise.part g η q (x' j) hc hy) f (𝓝 (Raise.part g η q x hc hy)) := by
    subst Y
    exact ((Cluster.group g η hc.1 q).cont.tendsto _).comp
      (tendsto_pi_nhds.mpr fun _ => hx)
  exact hu _ (Parent.packet g z i) _ (Cluster.child_output z i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
