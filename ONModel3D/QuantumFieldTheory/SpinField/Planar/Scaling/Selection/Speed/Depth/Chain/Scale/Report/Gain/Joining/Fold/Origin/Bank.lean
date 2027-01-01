module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Panel

/-! Apply the actual left dual and the invariant folding array to the measured limits before changing depth. -/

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

open Letter.Period.Magnetic.Short.Cubic (bank embedding)
open scoped Matrix

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Flow.Tuning κ} {o : F.Tables} {V : Flow.Family → ℝ}
    (B₀ : F.Solvable ι N r o V)

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem component (i : κ) (x : Band.EnergyIndex v 3 3 → ℝ) :
    (bank M W ρ F *ᵥ x) i = ∑ k, F.ends.left i k *
      (Short.Cubic.row M W ρ (F.topWord k Flow.Frame.unit.2) ⬝ᵥ x) := by
  simp only [Matrix.mulVec,bank,Matrix.of_apply,dotProduct,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,show ∀ t : ℝ, algebraMap ℝ ℝ t = t from fun _ => rfl,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun j _ => mul_assoc _ _ _

include hW hα hf hm hy hE

theorem folded (i : ι) :
    Tendsto (fun z : ℕ × ℕ => coeff 0 (Lag.outer B₀ E 0 z.1 z.2 0 y i)) (atTop.curry l)
      (𝓝 (∑ c, B₀.fold (i,c) * (bank M W ρ F *ᵥ embedding M W ρ w *ᵥ p) c)) := by
  simp only [component]
  refine (tendsto_finsetSum univ fun c _ => (tendsto_finsetSum univ fun k _ =>
    (point h hp W hW hα w M hf hm p hy hE k).const_mul (F.ends.left c k)).const_mul
      (B₀.fold (i,c))).congr fun z => ?_
  simp only [Lag.outer_coeff,mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun k _ => ?_
  rw [mul_left_comm (F.ends.left c k),mul_left_comm (B₀.fold (i,c))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
