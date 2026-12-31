module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Source.Plain

/-! The signed action preserves the functional on every open state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free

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

variable {q : ℕ} {T : ℝ}

open Network.Flow (Family Item Plain join leaf)
open Network.Flow.Mark (Space Leg)
open Speed.Depth.Radial.Magnetic.Word

variable {J : Type} [CommRing J] [Algebra ℝ J]
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] J)
    (W : Fin 2 → Label s) (χ : ℝ → QuotientRing (Fin r) a.drift M) (c : J)

open Recovery.Letter.Restart.Symmetry (Signed)
open Spin (Seed label)
open Network.Flow.Mark (word token)

theorem sign_word (J : Type) [CommRing J] [Algebra ℝ J] (g : Signed (Fin 2)) (w : Family) :
    Network.Flow.Mark.sign J g (word J w) = factor J g w • word J (permute g w) := by
  rw [Network.Flow.Mark.word,map_prod]
  simp only [Network.Flow.Mark.sign_token]
  rw [Finset.prod_smul]
  rfl

variable (V : Spectrum s 3) (p : Seed v)

theorem invariant (h : Available s) (hd : Δ ≤ 3) (g : Signed (Fin 2)) (x : Space J) :
    functional a M φ (label V p) χ c (Network.Flow.Mark.sign J g x) =
      functional a M φ (label V p) χ c x := by
  let L := functional a M φ (label V p) χ c
  have ho (w : Family) : L (Network.Flow.Mark.sign J g (word J w)) = L (word J w) := by
    rw [sign_word,map_smul,smul_eq_mul]
    change factor J g w * Network.Flow.Mark.moment L (permute g w) = Network.Flow.Mark.moment L w
    dsimp only [L]
    rw [functional_word,functional_word]
    exact (value_signed a M φ χ c V p h hd g w).symm
  induction x using AddMonoidAlgebra.induction_on with
  | of m =>
    have ht : word J (Network.Flow.Mark.Source.list id m) =
        AddMonoidAlgebra.single m (1:J) := by
      rw [Network.Flow.Mark.Source.list_word,Cut.Free.product,Multiset.map_id]
    have h₀ := ho (Network.Flow.Mark.Source.list id m)
    rw [ht] at h₀
    exact h₀
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [map_smul,map_smul,map_smul,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Free
end
