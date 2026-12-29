module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Bound.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Slice.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Series.Bound

/-! Scalar evaluation on a finite stationary algebra costs a finite
sum of the original weighted moments. No norm on the algebra is
needed, and all later estimates may adjust the input moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path

open Critical Reference Module MvPowerSeries
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period.Mark.Shift (lift_level)
open Letter.Center (reading)
open LocalTest (regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)


open Finset Meet.Reading.Orbit
open Meet.Reading.Orbit.Insertion.Variation (size_add)
open Letter.Period.Local.Control (Bound size_smul)
open Letter.Period.Mark
open UniqueCFT.Rigidity.Arc (Jet)

variable {p : ℕ}

theorem size_zero (v : Model Q Δ m A) (k p : ℕ) :
    Moment.size v.fixed k p (0 : regular v.fixed).val = 0 := by
  have h := size_smul k p (0:ℝ) (0 : regular v.fixed)
  rwa [zero_smul,norm_zero,zero_mul] at h

theorem size_sum {ι : Type*} (I : Finset ι) (f : ι → regular v.fixed)
    (k : ℕ) (hp : 2 ≤ p) :
    Moment.size v.fixed k p (∑ i ∈ I, f i).val ≤
      ∑ i ∈ I, Moment.size v.fixed k p (f i).val := by
  induction I using Finset.induction_on with
  | empty => rw [sum_empty,sum_empty,size_zero]
  | @insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (size_add k hp _ _).trans (add_le_add le_rfl ih)

variable {E : Type} [CommRing E] [Algebra ℝ E]
    (φ : MvPowerSeries (Fin r) ℝ →ₐ[ℝ] E) (M : ℕ) (L : Dual ℝ E)

theorem read_priced {F : regular v.fixed → ℝ} (hf : Bound F) :
    Priced v M (fun x => F (Slice.read φ M L x)) := by
  obtain ⟨k,p,hp,C,hC,hf⟩ := hf
  let Z (c : Fin r →₀ ℕ) := ‖L (∏ i, φ (X i) ^ c i)‖
  have hz (c) : 0 ≤ Z c := norm_nonneg _
  refine ⟨k,p,hp,C * ∑ c ∈ Jet.box (Fin r) M, Z c,
    mul_nonneg hC (sum_nonneg fun c _ => hz c),fun x => ?_⟩
  rw [mul_assoc,Finset.sum_mul]
  refine (hf _).trans (mul_le_mul_of_nonneg_left ?_ hC)
  rw [Slice.read]
  refine (size_sum (v := v) _ _ k hp).trans (sum_le_sum fun c hc => ?_)
  rw [size_smul]
  exact mul_le_mul_of_nonneg_left (amount_term_le hc k p x) (hz c)

theorem size_read_priced (v : Model Q Δ m A) (k : ℕ) (hp : 2 ≤ p) :
    Priced v M (fun x => Moment.size v.fixed k p (Slice.read φ M L x).val) :=
  read_priced φ M L (v := v) (F := fun x => Moment.size v.fixed k p x.val)
    ⟨k,p,hp,1,zero_le_one,fun _ => le_of_eq (one_mul _).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Path
end
