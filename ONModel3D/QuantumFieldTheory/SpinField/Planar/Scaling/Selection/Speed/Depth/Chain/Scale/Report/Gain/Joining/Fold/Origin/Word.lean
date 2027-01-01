module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Kernel.Mark
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Origin.Cut

/-! The actual stationary covariance on the square truncation has the separated neutral kernel as its normalized limit. -/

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

variable {he : Outer v} {z : Level s he 3} (π : Projection z) (w : Neutral s)
    (D : Seed.Stencil q) (hx : Function.Injective (origin D.x))
    (M : ℕ)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "Y" => label W.spectrum W.seed ∘ D.c

include hW hα hx

theorem raw (y : Fin r → ℝ) :
    Tendsto (fun n => u^n * ⟪(s.potential y).val,
      exterior (Seed.mark v) v.q n (D.order m n)⟫) atTop
      (𝓝 (∑ j, y j * ρ (kernel a M (Fin.cons (Smooth.neutral π w j) Y) (region (origin D.x))))) := by
  refine (tendsto_finsetSum univ fun j _ => (Kernel.mark M w π W.prepared hα hx j D.c).const_mul
    (y j)).congr fun n => ?_
  simp only [hW,integral h hp D]
  rw [s.potential_eq,map_sum,Submodule.coe_sum,sum_inner,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul,Submodule.coe_smul_of_tower,real_inner_smul_left,mul_left_comm]

theorem truncated (y : Fin r → ℝ)
    (hy : ∃ d > (0:ℝ), ∃ C > (0:ℝ), ∀ n : ℕ,
      ‖(s.potential y).val - (Hilbert.sample v.q (model_positive v)).localize
        (box n) (s.potential y).val‖ ≤ C*Real.exp (-(d*(n+1:ℕ)))) :
    Tendsto (fun n => u^n *
      Lag.covariance (Seed.mark v) n (D.order m n) v.q
        (Potential.Center.observe (model_positive v) (n^2) (s.potential y).val)) atTop
      (𝓝 (∑ j, y j * ρ (kernel a M (Fin.cons (Smooth.neutral π w j) Y) (region (origin D.x))))) := by
  simp only [covariance]
  have hb := zero_lt_one.trans (Smooth.base_one v)
  exact cut (model_positive v)
    (mul_pos (Real.rpow_pos_of_pos hb _) (pow_pos (Real.rpow_pos_of_pos hb _) _))
    hy (bounded _ _ (model_positive v) (k := q) (t := D.order m) (fun _ => List.length_ofFn))
    (raw h hp W hW hα π w D hx M y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
