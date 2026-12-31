module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Stencil

/-! The same ordered stencil carries the physical marked word and
the independent two-point reference of each leg, including the floors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open Critical hiding halfTurn
open Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Advances Cloud snap region)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances other_zero coord rotate_coord column_label)
open Letter.Packet.Field.Annulus.Symmetry (halfTurn)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open scoped Classical Topology


open Recovery.Letter
open Chain.Lookup.Symmetry.Interval.Leg (entry)
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Seed (Stencil)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m (A × Tag.Bits)}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    {ψ : Group3 →* Equiv.Perm A} (h : v.U.letter = bits ψ)
    (hp : 0 < entry v.system v.W 0 0) (Y : Signal.Mark → ℕ × Finset Site)
    (D : Stencil q) (j : ℕ)

def line : Cloud 2 := ![0,Pi.single 0 1]

theorem distinct : Function.Injective line := by
  have he : line 0 ≠ line 1 := by
    intro he
    have := congrFun he 0
    simp [line] at this
  intro i k
  fin_cases i <;> fin_cases k <;> simp [he,Ne.symm he]

theorem first (d : Spacing) : Smooth.sites (snap m j (d.val • line)) 0 = 0 := by
  funext k
  change ⌊(width m:ℝ)^j * (d.val * (0:ℝ))⌋ = (0:ℤ)
  simp

theorem second (d : Spacing) :
    Smooth.sites (snap m j (d.val • line)) 1 = axis ⌊(width m:ℝ)^j*d.val⌋₊ := by
  funext k
  change ⌊(width m:ℝ)^j * (d.val * (Pi.single 0 1 : Fin 3 → ℝ) k)⌋ = _
  by_cases hk : k = 0
  · subst k
    simp only [axis,Pi.single_eq_same,mul_one]
    exact (Int.natCast_floor_eq_floor (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) j)
      d.property.le)).symm
  simp [axis,Pi.single_eq_of_ne hk]

def place (m : ℕ) : Fin q ≃ Index (D.order m j) := finCongr List.length_ofFn.symm

theorem get (m : ℕ) (i : Fin q) :
    (D.order m j).get (place D j m i) =
      (Smooth.sites (snap m j D.x) i,⌊(width m:ℝ)^j*(D.d i).val⌋₊,D.c i) := by
  simp [Stencil.order,place]
  exact ⟨rfl,rfl,rfl⟩

local notation "w" => D.order m j

def arrange (v : Model Q Δ m (A × Tag.Bits)) :
    Fin q ≃ ↥(panel v.K Y (Seed.mark v) w).legs :=
  (place D j m).trans (enumerate v.K Y (Seed.mark v) w)

theorem pair (i : Fin q) :
    Profile.scalar (Seed.source a)
      ((panel v.K Y (Seed.mark v) w).pair (arrange Y D j v i).val) =
      Seed.actual a (Seed.physical v h hp) (fun _ => 0 : Fin 2 → Fin 2)
        (Smooth.sites (snap m j ((D.d i).val • line))) := by
  apply Seed.raw
  intro ω
  change Seed.mark v 0 (ω 0) * Seed.mark v 0 (ω (axis ((w).get (place D j m i)).2.1)) = _
  rw [get,Fin.prod_univ_two,first,second]

def product (v : Model Q Δ m (A × Tag.Bits)) (Y : Signal.Mark → ℕ × Finset Site)
    (u : List Signal.Mark) (x : ↥(sites v.K Y u) → A × Tag.Bits) : ℝ :=
  ∏ i, marker v.K Y (Seed.mark v) u i x

theorem word :
    Profile.scalar (Seed.source a) (product v Y w) =
      Seed.actual a (Seed.physical v h hp) D.c (Smooth.sites (snap m j D.x)) := by
  apply Seed.raw
  intro ω
  refine (Fintype.prod_equiv (place D j m) _ _ fun i => ?_).symm
  change Seed.mark v (D.c i) (ω (Smooth.sites (snap m j D.x) i)) =
    Seed.mark v ((w).get (place D j m i)).2.2 (ω ((w).get (place D j m i)).1)
  rw [get]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
