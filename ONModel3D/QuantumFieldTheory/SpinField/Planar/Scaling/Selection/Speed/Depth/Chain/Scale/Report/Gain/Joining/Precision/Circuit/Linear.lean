module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Response

/-! Take the limit of the complete single-site contribution, including the projection onto the total unmarked slot. -/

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


include hd hx he in
theorem row_tendsto (z : Site) (q : ℝ) :
    Tendsto (fun j => Parent.row g l y p (d' j) z pad (x' j) q) f
      (𝓝 (Parent.row g l y p d z pad x q)) := by
  refine (response_limit l y p d hd he z).add ?_
  unfold Parent.ordinary
  refine restore_limit p ?_ (tendsto_finsetSum _ fun i _ => single_limit g x hx η z i q)
  exact tendsto_finsetSum _ fun i _ =>
    old_limit g l (Parent.bare d p) pad (bare_limit p d hd) η z (zone m t) i (rule hc 0)

include hd hx he in
theorem linear_tendsto (q : ℝ) (Y : Finset Site) :
    Tendsto (fun j => Parent.linear g l y p (d' j) pad (x' j) q Y) f
      (𝓝 (Parent.linear g l y p d pad x q Y)) := by
  by_cases hY : Y.card = 1
  · obtain ⟨z,rfl⟩ := card_eq_one.mp hY
    simp only [Parent.linear_single]
    exact tendsto_pi_nhds.mpr fun c => tendsto_pi_nhds.mp
      (row_tendsto g l y p d pad x hd hx he z q) (c ⟨z,mem_singleton_self _⟩)
  simp only [Parent.linear_zero g l y p _ pad _ hY]
  exact tendsto_const_nhds

include hd hx he in
theorem plane_tendsto
    (hP : ∀ z w a, Tendsto (fun j => (P' j z w).mass a) f (𝓝 ((P z w).mass a))) (q : ℝ) :
    Tendsto (fun j => plane g l y p (d' j) pad (x' j) (P' j) q) f
      (𝓝 (plane g l y p d pad x P q)) := by
  refine tendsto_pi_nhds.mpr fun Y => (linear_tendsto g l y p d pad x hd hx he q Y).add ?_
  exact tendsto_finsetSum _ fun e _ =>
    tendsto_const_nhds.smul (value_limit g η (zone m t) pad P (fun _ => rule hc 0)
      l.edge l.small l.lattice d U Y x (fun Z => Law.array (fun _ : ↥Z => p)) hd hx hP q e)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
