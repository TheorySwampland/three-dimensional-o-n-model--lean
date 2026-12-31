module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Observed

/-! The extra kernel uses only the mixed word. The remaining
observation is drawn from the center posterior, which is unchanged
when both the known record and the actual center angles are fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Carrier.Tier (coarse mix)
open Raw (Draw Evidence Weight Probe)
open Stress.Fixed.Construction.Mesh.Root.Block (index tile)
open LayerBridge.Exterior (read)
open Joining.Seed
open scoped Classical ENNReal ProbabilityTheory

namespace Lottery

variable {F C E W : Type} [Fintype F] [Fintype C] [Fintype E]
    [Nonempty F] [Nonempty C] [MeasurableSpace F] [MeasurableSingletonClass F]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    [MeasurableSpace E] [MeasurableSingletonClass E]
    {ℓ N t : ℕ} {S : Set Site} {i : ↥(box N)} {Λ T : Finset Site}
    {P : Recovery.Letter.Sensor F 0 ℓ} {K : F → Law C} {J : C → Law E}
    [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]
    {w : Weight Λ W} {u : Probe Λ W} {D : Evidence W}
local notation "Ω" => SpinConfiguration 2

variable (P K J S)

omit [MeasurableSpace E] [MeasurableSingletonClass E] [Nonempty F] [Nonempty C] in
theorem extra_measurable (y : Word (C × E) N) :
    Measurable fun x : Sample F C N => (extra K J (mask S) x.1).mass y :=
  (measurable_of_finite (fun w => (extra K J (mask S) w).mass y)).comp measurable_fst

def supplement (N : ℕ) : Kernel (Sample F C N) (Word (C × E) N) :=
  ticket (p := fun x => extra K J (mask S) x.1) (g := fun _ y => y)
    (extra_measurable (K := K) (J := J) (S := S)) (fun _ => measurable_const)

omit [Nonempty F] [Nonempty C] in
theorem stays : Grade.Stays ℓ T (supplement (K := K) (J := J) (S := S) N) :=
  fun _ _ _ => rfl

instance supplement_markov : IsMarkovKernel (supplement (K := K) (J := J) (S := S) N) := by
  unfold supplement
  infer_instance

namespace Render

variable {S} (g : Render u D ℓ S T i t F C E)

omit [Nonempty F] [Nonempty C] in
omit [Fintype W] [MeasurableSingletonClass W] in
theorem measurable_read (z : F) : Measurable fun x => u.read.view (g.draw x z) :=
  u.read.measurable.comp (g.measurable_draw z)

def channel : Kernel (Data F C E N) (Draw Λ W) :=
  ticket (p := conditional P K i) (g := fun x z => u.read.view (g.draw x z))
    (mass_measurable P K i) g.measurable_read

instance channel_markov : IsMarkovKernel (g.channel P K) := by
  unfold channel
  infer_instance

omit [Nonempty C] in
theorem local_eq (h : u.known.Adds D) (x y : Data F C E N) (he : u.known.same (g.wall x) (g.wall y))
    (hc : ∀ j ∈ tile 0 ℓ i.val, x.1.2 j = y.1.2 j) :
    g.channel P K x = g.channel P K y := by
  apply ticket_eq
  · have hi := (g.active h x y he i (Reflect.Trial.in_window.mpr fun j => by simp)).2 g.miss
    have hp : P.read x.1.2 i.val = P.read y.1.2 i.val :=
      Law.ext (funext fun z => P.support _ z hc)
    unfold conditional
    rw [hp,hi]
  intro z
  have hk := (g.keep h x z).trans (he.trans (g.keep h y z).symm)
  exact g.reading x.1.2 y.1.2 (finish S x z) (finish S y z) hk (by
    simp [finish,merge,complete,mask,g.miss])

end Render

end Lottery

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
