module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Stationary
public import Mathlib.Order.Filter.Curry

/-! Pass first through a fixed physical depth and then through the separated scaling limit for one exterior template. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Critical Reference Finset Filter MeasureTheory
open Meet.Reading (Hilbert)
open Meet.Restart.Layer (shiftMap shiftMap_zero)
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic.Short (Cloud snap origin snap_origin region)
open Selection.Return.Local
open LocalTest (regular)
open Smooth (sites)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Chain.Scale.Report.Gain.Carrier.Contact (model_positive)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Recovery.Letter
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0)

local notation "b" => (width m:ℝ)
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

open Letter.Period.Magnetic.Short.Free (Fields)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Letter.Period.Magnetic.Short.Spin (label)
open Smooth (kernel)
open Meet.Mixing (mean)

variable {α : ℝ} (W : Fields a α) (hW : W.seed = Seed.physical v h hp) (hα : Δ < α)

open Letter.Period (Neutral)
open Letter.Packet.Field.Low (Outer)
open Letter.Period.Magnetic

variable (w : Neutral s)
    (M : ℕ)

local notation "ρ" => residue a.drift M a.experiment.zero

open Network

open scoped Matrix

open WordJet PowerSeries
open Flow.Mark (exterior_top)

variable {κ : Type} {F : Flow.Frame κ} (hf : Flow.Fit F) (hm : F.period = (width m:ℝ))
    {X : Type} [Zero X] {y : X} (p : Fin r → ℝ) (hy : Small v (s.potential p))
    {E : ℕ → ℕ → List Signal.Mark → X → X → Direction}
    {l : Filter ℕ}
    (hE : ∀ j t, Positive (Seed.mark v) t v.q →
      Tendsto (fun i => coeff 0 (E i j t 0 y)) l (𝓝 (reading v (s.potential p) j t)))

theorem curry {l : Filter ℕ} {f : ℕ → ℕ → ℝ} {g : ℕ → ℝ} {a : ℝ}
    (h : ∀ᶠ j in atTop, Tendsto (f j) l (𝓝 (g j))) (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun z : ℕ × ℕ => f z.1 z.2) (atTop.curry l) (𝓝 a) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
  obtain ⟨U,hU,ho,ha⟩ := mem_nhds_iff.mp hS
  rw [eventually_curry_iff]
  filter_upwards [h,hg.eventually (ho.mem_nhds ha)] with j hj hu
  exact hj.eventually (mem_of_superset (ho.mem_nhds hu) hU)

include hW hα hf hm hy hE

theorem point (k : Fin F.ends.count) :
    Tendsto (fun z : ℕ × ℕ => Lag.volume F 0 z.1 *
      coeff 0 (E z.2 z.1 (Lag.marks F 0 z.1 k) 0 y)) (atTop.curry l)
      (𝓝 (Short.Cubic.row M W ρ (F.topWord k Flow.Frame.unit.2) ⬝ᵥ
        (Short.Cubic.embedding M W ρ w *ᵥ p))) := by
  simp only [marks hm,volume hm]
  refine curry (l := l) (f := fun j i => (b^(3:ℝ))^j *
    coeff 0 (E i j ((stencil (F.topWord k Flow.Frame.unit.2)).order m j) 0 y))
    ?_ (stationary h hp W hW hα w M (exterior_top hf k) p hy)
  filter_upwards [positive h hp W hW hα (stencil (F.topWord k Flow.Frame.unit.2))] with j hj
  exact (hE j _ hj).const_mul _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
