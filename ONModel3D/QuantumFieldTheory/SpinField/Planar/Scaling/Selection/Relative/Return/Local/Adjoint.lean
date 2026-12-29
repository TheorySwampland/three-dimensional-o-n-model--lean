module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Transport

/-! The same Green operator gives a splitting on ordinary duals.
The formal transpose of the scaled posterior lifts its fixed readers
through the same detector variables as the ordinary columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Setup)
open Letter.Period.Mark.Shift (piece lift_level)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {he : Outer v} {U : EnergyIndex v d → regular v.fixed}
    {G : Module.End ℝ (regular v.fixed)}

theorem dual_split (hd : d ≤ 3)
    (h : Letter.Center.Splits (atEnergy d v) U (Letter.Packet.row (energyReadings (d := d) he)) G) :
    Letter.Center.Splits (Dual.transpose (atEnergy d v)) (Letter.Packet.row (energyReadings (d := d) he))
      (fun i => Dual.eval ℝ (regular v.fixed) (U i)) (Dual.transpose G) := by
  let P := atEnergy d v
  let J := energyReadings (d := d) he
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    apply LinearMap.ext
    intro x
    exact congrFun (energyReadings_invariant he x) i
  · intro i j
    change Letter.Packet.row J j (U i) = if i = j then 1 else 0
    rw [h.pin j i]
    by_cases hij : i = j
    · subst j
      rfl
    · rw [ite_eq_right (Ne.symm hij),ite_eq_right hij]
  · intro i z
    change z (G (U i)) = 0
    rw [green_mode hd h i,map_zero]
  · intro z
    apply LinearMap.ext
    intro x
    change z (G x) - z (G (P x)) = z x - (∑ i, z (U i) • Letter.Packet.row J i) x
    have hz := congrArg z (green_sub hd h x)
    simpa only [P,J,Letter.Packet.row,LinearMap.comp_apply,LinearMap.proj_apply,map_sub,
      map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm] using hz

variable (s : Setup v r)

def adjointRescale (d : ℝ) :
    Module.End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (Dual ℝ (regular v.fixed))) :=
  lift (fun a => Dual.transpose (piece (rescale s d) a))

theorem adjoint_start (d : ℝ) (D : Series (Fin r) (Dual ℝ (regular v.fixed))) :
    term 0 (adjointRescale s d D) = Dual.transpose (atEnergy d v) (term 0 D) := by
  rw [adjointRescale,lift_initial]
  apply LinearMap.ext
  intro x
  change term 0 D (term 0 (rescale s d (embed x))) = term 0 D (atEnergy d v x)
  rw [start,initial]

theorem read_adjoint (d : ℝ) (D : Series (Fin r) (Dual ℝ (regular v.fixed)))
    (x : Series (Fin r) (regular v.fixed)) :
    Letter.Center.reading (adjointRescale s d D) x = Letter.Center.reading D (rescale s d x) := by
  have h : Letter.Center.reading (adjointRescale s d D) =
      (Letter.Center.reading D).comp (rescale s d) := by
    apply scalar_ext
    intro y
    rw [adjointRescale,Letter.Center.adjoint,LinearMap.comp_apply]
    congr 1
    apply Series.ext
    intro a
    rw [lift_embed]
    rfl
  exact DFunLike.congr_fun h x

theorem left_level (hd : d ≤ 3)
    (h : Letter.Center.Splits (atEnergy d v) U (Letter.Packet.row (energyReadings (d := d) he)) G) :
    ∃ (D : EnergyIndex v d → Series (Fin r) (Dual ℝ (regular v.fixed)))
      (H : Matrix (EnergyIndex v d) (EnergyIndex v d) (MvPowerSeries (Fin r) ℝ)),
      (∀ i, term 0 (D i) = Letter.Packet.row (energyReadings (d := d) he) i) ∧
      (∀ i k, constantCoeff (H i k) = 0) ∧
      ∀ i x, Letter.Center.reading (D i) (rescale s d x) =
        Letter.Center.reading (D i) x + ∑ k, H i k * Letter.Center.reading (D k) x := by
  obtain ⟨D,L,hD,_,hL,hm⟩ := lift_level (dual_split hd h) (adjoint_start s d)
  let H := Matrix.transpose L
  refine ⟨D,H,hD,fun i k => hL k i,?_⟩
  intro i x
  rw [← read_adjoint,hm]
  have hread :
      Letter.Center.reading (D i + ∑ k, L k i • D k) =
        Letter.Center.reading (D i) + ∑ k, L k i • Letter.Center.reading (D k) := by
    apply scalar_ext
    intro y
    simp only [Letter.Center.reading_embed,LinearMap.add_apply,LinearMap.sum_apply,
      LinearMap.smul_apply,map_add,map_sum,evaluate_smul,smul_eq_mul]
  rw [hread]
  simp only [H,Matrix.transpose_apply,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
