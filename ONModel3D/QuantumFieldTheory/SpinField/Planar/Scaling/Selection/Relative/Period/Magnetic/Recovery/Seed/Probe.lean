module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.ChangeProduct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply

/-! Ordinary cylinder probes read summable errors after multiplication and any fixed translation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Letter.Period.Mark
open Letter.Packet (Absolute)
open UniqueCFT.Rigidity.Arc (read_box)
open Meet.Reading.Orbit.Moment (size size_nonneg)

private theorem read_box_eq (x : Test) {d : Fin r →₀ ℕ} (hd : d ∈ Jet.box (Fin r) M) :
    coeff d (reading s.dynamics.Q x) = coeff d
      (∑ b ∈ Jet.box (Fin r) M, monomial b 1 * evaluate (term b s.dynamics.Q) x) := by
  rw [reading,value_coeff,map_sum]
  simp only [coeff_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  have hb : e.1 ∈ Jet.box (Fin r) M :=
    Slice.box_down hd ((le_add_of_nonneg_right (show 0 ≤ e.2 from bot_le)).trans_eq
      (mem_antidiagonal.mp he))
  rw [sum_eq_single_of_mem e.1 hb]
  · rw [coeff_monomial_same,one_mul,evaluate_coeff]
  intro b _ hne
  rw [coeff_monomial_ne hne.symm,zero_mul]

theorem read_formula (x : Test) (L : Dual ℝ B) :
    L (a.eval M (reading s.dynamics.Q x)) =
      ∑ c ∈ Jet.box (Fin r) M,
        term c s.dynamics.Q (Slice.read (a.eval M) M (shifted a M L c) x) := by
  have hh : a.eval M (reading s.dynamics.Q x) = a.eval M
      (∑ b ∈ Jet.box (Fin r) M, monomial b 1 * evaluate (term b s.dynamics.Q) x) := by
    rw [read_box (a.eval M) (a.eval_tail M),read_box (a.eval M) (a.eval_tail M)]
    exact sum_congr rfl fun _ he => by rw [read_box_eq M x he]
  rw [hh,map_sum,map_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [map_mul,Slice.dual (a.eval M) (a.eval_tail M)]
  rfl

theorem multiply_admits (z : regular v.fixed) : Admits (LocalTest.multiply z) := by
  have hp := size_nonneg v.fixed 1 4 z.val
  refine ⟨1,4,by norm_num,4*2^0*size v.fixed 1 4 z.val,by positivity,fun y => ?_⟩
  rw [mul_assoc]
  exact (Letter.Center.Test.norm_le _).trans (Product.times_size v 0 le_rfl z y)

theorem shift_admits (v : Model Q Δ m A) (u : Site) : Admits (shiftMap v.fixed v.homogeneous u) :=
  extends_admits ⟨Meet.Restart.Layer.translate v.homogeneous u,fun _ => rfl⟩

theorem tested (z : regular v.fixed) (y : Site) (L : Dual ℝ B)
    {x : ℕ → Test} (h : ∀ H : Dual ℝ B, Absolute fun n => Slice.read (a.eval M) M H (x n)) :
    Summable fun n => L (a.eval M (Pair.raw s y (embed z) (x n))) := by
  simp_rw [Pair.raw_apply,LocalTest.blend_comm (embed z),LocalTest.blend_embed,
    read_formula a M,Slice.read_linear]
  exact summable_sum fun c _ =>
    (read_absolute (v := v) (Letter.Period.Local.Control.coefficient s c)
      ((multiply_admits z).run ((shift_admits v y).run (h (shifted a M L c))))).of_norm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
