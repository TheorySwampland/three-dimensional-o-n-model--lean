module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Digit.Polynomial
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Scale

/-! The lattice multiplier acts diagonally in the power basis.
The coefficient of degree k in a translated level-d reading is a
moving left eigenvector for the level d-k multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows

open Critical Reference Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {z : Frame s T d}
    {p : Rows z}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {M N : ℕ} {u : Site}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous

theorem Polynomial.dilation (h : p.Polynomial a M u N) (i : EnergyIndex v T d)
    (x : Test) (n : ℕ) :
    ∑ k ∈ range N, (n:ℝ)^k • a.eval M (p.power u N k i (rescale s d x)) =
    ∑ k ∈ range N, (n:ℝ)^k • ((width m:ℝ)^k • (a.eval M (p.power u N k i x) +
      ∑ j, a.eval M (z.increment i j) * a.eval M (p.power u N k j x))) := by
  rw [← h i,Local.Projection.dilate,p.motion,map_add,map_sum,h i x]
  simp only [map_mul,h _ x (n * width m)]
  simp only [Nat.cast_mul,mul_pow,mul_smul,mul_sum,mul_smul_comm,
    smul_add,smul_sum,sum_add_distrib]
  rw [add_right_inj,sum_comm]

theorem Polynomial.scale (h : p.Polynomial a M u N) {k : ℕ} (hk : k < N)
    (i : EnergyIndex v T d) (x : Test) :
    a.eval M (p.power u N k i (rescale s (d-k) x)) =
      a.eval M (p.power u N k i x) +
        ∑ j, a.eval M (z.increment i j) * a.eval M (p.power u N k j x) := by
  have he := Local.unique_expansion
    (fun k => a.eval M (p.power u N k i (rescale s d x)))
    (fun k => (width m:ℝ)^k • (a.eval M (p.power u N k i x) +
      ∑ j, a.eval M (z.increment i j) * a.eval M (p.power u N k j x))) N
    (h.dilation i x) k hk
  have hw : (0:ℝ) < width m := zero_lt_two.trans v.wide
  rw [Local.Projection.rescale_power k,map_smul,smul_eq_mul,map_mul,c_eq_algebraMap,AlgHom.commutes,
    ← Algebra.smul_def] at he
  exact smul_right_injective _ (pow_ne_zero k hw.ne') he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows
end
