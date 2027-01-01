module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Linear

/-! Derive convergence of all fixed output activities from the actual finite rows and eventually complete domains. -/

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

variable {W : ι → Finset Site} {E : ι → Finset (Finset Site)}

include hd hx he in
theorem local_limit (q : ℝ) (hw : Tendsto W f atTop) (hs : ∀ Y, ∀ᶠ j in f, Draw.Covers m H Y (E j))
    (hP : ∀ z w a, Tendsto (fun j => (P' j z w).mass a) f (𝓝 ((P z w).mass a))) :
    Tendsto (fun j => step g l y p (d' j) pad (x' j) (W j) (P' j) q (E j)) f
      (𝓝 (plane g l y p d pad x P q)) := by
  refine tendsto_pi_nhds.mpr fun Y =>
    (tendsto_pi_nhds.mp (plane_tendsto g l y p d pad x P hd hx he hP q) Y).congr' ?_
  filter_upwards [hw.eventually (eventually_ge_atTop Y),hs Y]
    with j hY hj
  exact (step_local g l y p (d' j) pad (x' j) (W j) (P' j) hY hj q).symm

include hd in
theorem rules_limit (hw : Tendsto W f atTop)
    (hP : ∀ᶠ j in f, Controlled l y p (d' j) (W j) (P' j))
    (hc' : ∀ z w a, (P z w).mass a =
      (rule hc 0 w).mass a + y.edit.change p (Parent.inputs l h m d z) w a)
    (z : Site) (w : Word A m) (a : A) :
    Tendsto (fun j => (P' j z w).mass a) f (𝓝 ((P z w).mass a)) := by
  rw [hc']
  refine (tendsto_const_nhds.add (change_limit l y p d hd z w a)).congr' ?_
  filter_upwards [hw.eventually (eventually_ge_atTop ({z} : Finset Site)),hP] with j hz hj
  exact (hj z (hz (mem_singleton_self _)) w a).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
