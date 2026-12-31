module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Driven
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Symmetric

/-! Closure properties of absolutely summable regular tests under continuous maps and finite rank corrections. -/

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

open Letter.Packet (Absolute Controlled Extends)
open Letter.Period.Local.Control (Bound bound_norm of_limit size_smul size_sub)
open Meet.Reading.Orbit.Moment (size size_nonneg)
open Meet.Reading.Orbit.Insertion.Variation (size_add)

variable {P : Module.End ℝ (regular v.fixed)} {x y : ℕ → regular v.fixed}

def Admits (P : Module.End ℝ (regular v.fixed)) :=
  Bound fun x => ‖(P x).val‖

theorem extends_admits (h : Extends P) : Admits P := by
  obtain ⟨G,hG⟩ := h
  refine (bound_norm.smul (norm_nonneg G)).mono fun x => ?_
  rw [← hG]
  exact G.le_opNorm _

theorem Admits.size (h : Admits P) (k p : ℕ) (hp : 2 ≤ p) :
    Bound (fun y => Meet.Reading.Orbit.Moment.size v.fixed k p (P y).val) :=
  of_limit (T := P) (U := fun _ => P) (fun _ => h) (fun _ => tendsto_const_nhds) k p hp

theorem Admits.input (h : Admits P) {f : regular v.fixed → ℝ} (hf : Bound f) :
    Bound fun x => f (P x) := by
  obtain ⟨k,p,hp,C,hC,hi⟩ := hf
  exact ((h.size k p hp).smul hC).mono (fun x => hi _)

theorem Admits.comp (h : Admits P) {D : Module.End ℝ (regular v.fixed)}
    (hd : Admits D) : Admits (P.comp D) := hd.input h

theorem Admits.run (h : Admits P) (hx : Absolute x) : Absolute fun n => P (x n) := by
  intro k p hp
  obtain ⟨l,q,hq,C,_,hi⟩ := h.size k p hp
  exact Summable.of_nonneg_of_le (fun _ => size_nonneg ..) (fun _ => hi _)
    ((hx l q hq).mul_left C)

theorem Admits.pow (h : Admits P) (n : ℕ) : Admits (P^n) := by
  induction n with
  | zero => rw [pow_zero]; exact bound_norm
  | succ n ih => rw [pow_succ']; exact h.comp ih

theorem Admits.sub (h : Admits P) {D : Module.End ℝ (regular v.fixed)}
    (hd : Admits D) : Admits (P-D) := by
  unfold Admits at *
  exact (h.add hd).mono fun _ => norm_sub_le ..

theorem add_absolute (hx : Absolute x) (hy : Absolute y) : Absolute fun n => x n + y n := by
  intro k p hp
  exact Summable.of_nonneg_of_le (fun _ => size_nonneg ..) (fun n => size_add k hp (x n) (y n))
    ((hx k p hp).add (hy k p hp))

theorem sub_absolute (hx : Absolute x) (hy : Absolute y) : Absolute fun n => x n - y n := by
  intro k p hp
  exact Summable.of_nonneg_of_le (fun _ => size_nonneg ..) (fun n => size_sub k hp (x n) (y n))
    ((hx k p hp).add (hy k p hp))

theorem sum_absolute {ι : Type} (I : Finset ι) (u : ι → ℕ → regular v.fixed)
    (h : ∀ i ∈ I, Absolute (u i)) : Absolute fun n => ∑ i ∈ I, u i n := by
  intro k p hp
  exact Summable.of_nonneg_of_le (fun _ => size_nonneg ..)
    (fun n => Band.Path.size_sum I (fun i => u i n) k hp)
    (summable_sum fun i hi => h i hi k p hp)

theorem scalar_absolute {z : ℕ → ℝ} (hz : Summable fun n => ‖z n‖) (w : regular v.fixed) :
    Absolute fun n => z n • w := by
  intro k p _
  simp only [size_smul]
  exact hz.mul_right _

theorem read_absolute {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {J : regular v.fixed →ₗ[ℝ] E} (hj : Controlled J) (hx : Absolute x) :
    Summable fun n => ‖J (x n)‖ := by
  obtain ⟨k,p,hp,C,_,hi⟩ := hj
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => hi _)
    ((hx k p hp).mul_left C)

theorem finite_admits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {J : regular v.fixed →ₗ[ℝ] E} (hj : Controlled J)
    (D : E →ₗ[ℝ] regular v.fixed) : Admits (D.comp J) := by
  let D' := ((regular v.fixed).subtype.comp D).toContinuousLinearMap
  have hh : Bound (fun x => ‖J x‖) := hj
  exact (hh.smul (norm_nonneg D')).mono fun _ => D'.le_opNorm _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed
end
