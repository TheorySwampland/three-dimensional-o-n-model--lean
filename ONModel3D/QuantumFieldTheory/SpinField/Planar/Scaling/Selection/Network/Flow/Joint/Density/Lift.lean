module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Channels
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Residue

/-! Specialization before or after removing all old marks produces the same physical point mode. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open QFTInfra.Foundation (Point)
open Letter.Period Letter.Period.Magnetic.Germ
open Letter.Period.Magnetic.Print (Character)
open Mark (Book Similar Center Dilates moment)
open scoped Matrix Classical

variable {κ τ J : Type} [CommRing J] [Algebra ℝ J]
    [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} {r : ℕ} {u : Wide}
    {x : (Fin r → ℝ) → Table.Map F.Tone}
    {D : Fin r → MvPowerSeries (Fin r) ℝ} {M : ℕ}
    {π : Reading (Separated.Quotient D M) J} {T : Fin r → J}
    {s : F.Solvable τ N r o V} {b : Book κ}
    {L : Mark.Space J →ₗ[J] J} {d : Module.End J (κ → J)}
    {χ : ℝ → J} {I : Family → Point 2 → J} {m : J}

local notation "Y₀" => word D M π o u x
local notation "P₀" => matrixRead D M π u x
local notation "A₀" => result D M π T u x
local notation "D₀" => Matrix.of (Book.entry d)
local notation "q₀" => χ F.ratio.val
local notation "e₀" => χ ((F.period^N.soft)⁻¹)
local notation "W₀" => Wall.pointColumn F L (e₀)
local notation "H₀" => F.halo N s.motor.density s.motor.density_weight s.motor.zeroth s.motor.zeroth_weight
local notation "X₀" => endpoints D M π s.motor u x
local notation "U₀" => π ∘ read o u x D M (F.husks N s.motor.zeroth s.motor.zeroth_weight)
local notation "R₀" => fun t => sumOf (Annulus.near F N (moment L) I (e₀) m t)

namespace Actual

variable (a : Actual s u x D M π T b L d χ I)



def atZero (F : Frame κ) (N : Tuning κ)
    (o : F.Tables) (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)
    (D : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ) (c : Fin 2) (i : κ) :=
  ∑ k, F.ends.left i k • Letter.Period.Magnetic.Germ.sample D M
    (Mark.datum o u x (F.pointChain N k c 0))

omit [Nonempty κ] in
include a in
theorem projection (c : Fin 2) (i : κ) :
    π (atZero F N o u x D M c i) = W₀ c i := by
  rw [a.pointColumn c,Annulus.inputRow,atZero,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc := a.ample.margins.sample a.fit a.placement k c
  have hp : Plain (F.sample N k c).1 := Pattern.plain _ _ _
  have he := Wall.point a.fit a.similar a.character a.centered a.ends a.placement
    a.printed a.ample hc hp c 0
  rw [pow_zero,one_mul,Finset.range_zero,Finset.sum_empty,add_zero] at he
  rw [map_smul]
  exact congrArg (F.ends.left i k • ·) he.symm

omit [Nonempty κ] in
include a in
theorem reduce (hz : ∀ j, MvPowerSeries.constantCoeff (D j) = 0) (c : Fin 2) (i : κ) :
    Separated.residue hz (atZero F N o u x D M c i) =
      ∑ k, F.ends.left i k * V (F.pointChain N k c 0) := by
  rw [atZero,map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,sample_zero,Mark.datum,a.base,F.put_slice,s.steady u]

end Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
