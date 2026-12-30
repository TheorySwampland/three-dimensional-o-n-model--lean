module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Principal

/-! The direct kernel of a short cluster has a single magnetic
term modulo bounded weighted sequences. Its coefficient comes
from the fixed low spectrum, independent of the outer labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}
open Letter.Period.Magnetic.Germ (WeakBound)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)

variable {a M} {V : Spectrum s 3} {P : Fin q → Label s} {W : Fin 2 → Label s}
    {x : Cloud q} {t : QuotientRing (Fin r) a.drift M} {α : ℝ}
    {c : Fin 2 → QuotientRing (Fin r) a.drift M}

theorem Principal.asymptotic (hp : Principal a M V P W x t α c)
    (h : Available s) (ht : residue a.drift M a.experiment.zero t = b^(-Δ))
    (hΔ : 0 < Δ) (hx : Function.Injective x)
    (O : Fin p → Label s) {y : Cloud p} (hy : Function.Injective (origin y)) :
    WeakBound (fun n : ℕ => (b^α)^n • ((t^q)^n * direct a M P O (smaller m n x) y -
      t^n * primary a M W O y c)) := by
  let _ := Letter.Scalar.finite_ring a.drift M
  obtain ⟨T,hT,hw⟩ :=
    ((eventually_ge_atTop (3:ℝ)).and (weak_cut a M h P O hx hy hp.upper)).exists
  obtain ⟨U⟩ := h.2 T hT
  have hh := weak_add (weak_product (powers a M t ht hΔ q) (hw U))
    (hp.weak_expansion h U O hx hy)
  simp only [mul_smul_comm,mul_sub,← smul_add,sub_add_sub_cancel] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short
end
