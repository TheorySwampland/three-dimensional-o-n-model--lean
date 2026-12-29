module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Unique
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Real
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Tangent

/-! Invariant columns for the original posterior in the same packet
used by the detector. Their gradients and the actual potential
tangent agree after imposing stationarity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Critical NonGaussian Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Packet.Field

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r)
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

structure Neutral (s : Low.Setup v r) where
  column : Fin r → Series (Fin r) ↥(v.U.Sym v.fixed)
  increment : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ)
  initial : ∀ j, term 0 (column j) = s.dynamics.basis j
  normal : ∀ i j, evaluate (s.reading i).column (column j) = if i = j then 1 else 0
  zero : ∀ i j, constantCoeff (increment i j) = 0
  motion : ∀ j, packetTransfer s (column j) = column j + ∑ i, increment i j • column i

theorem neutral : Nonempty (Neutral s) := by
  obtain ⟨V,L,hV,hN,hL,h⟩ := Mark.Shift.lift_basis s.dynamics.split (packetTransfer_zero s)
  exact ⟨⟨V,L,hV,hN,hL,h⟩⟩

variable {s} (w : Neutral s)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "δ₀" => packetGradient (v := v) 0

theorem Neutral.identify
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (he : Low.Outer v)
    (ht : ∀ j (g : Dual ℝ (LocalTest.regular v.fixed)),
      a.eval M (evaluate (g.comp δ₀) (packetTransfer s (packetTangent s j))) =
        a.eval M (evaluate (g.comp δ₀) (packetTangent s j +
          ∑ i, pderiv j (s.dynamics.F i) • packetTangent s i))) :
    (∀ j (g : Dual ℝ (LocalTest.regular v.fixed)),
      a.eval M (evaluate (g.comp δ₀) (packetTangent s j)) =
        a.eval M (evaluate (g.comp δ₀) (w.column j))) ∧
      ∀ i j, a.eval M (pderiv j (s.dynamics.F i)) = a.eval M (w.increment i j) := by
  have hk (j : Fin r) (z : ↥(v.U.Sym v.fixed)) (hz : δ₀ z = 0) (d : Fin r →₀ ℕ) :
      δ₀ (Mark.Shift.piece (packetTransfer s) d z) = 0 := by
    apply packetTransfer_preserves_gradient s j (embed z) _ 0 d
    intro b
    rw [term_embed]
    split
    · exact hz
    exact map_zero _
  have hn (i j) : evaluate (s.reading i).column (packetTangent s j) =
      evaluate (s.reading i).column (w.column j) :=
    (packetTangent_read s i j).trans (w.normal i j).symm
  exact Mark.Slice.unique (a.eval M) (a.eval_tail M)
    (E := ↥(v.U.Sym v.fixed)) (V := LocalTest.regular v.fixed)
    (T := packetTransfer s) (δ := δ₀) (J := fun i => (s.reading i).column)
    (U := s.dynamics.basis) (P := v.U.reduced v.homogeneous v.estimates)
    (x := packetTangent s) (w := w.column) (b := w.increment)
    (c := Matrix.of fun i j => pderiv j (s.dynamics.F i))
    (packetTransfer_zero s) hk (s.real_comparison hν hS hp hQ he)
    w.initial hn s.dynamics.graph.flat w.motion ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
