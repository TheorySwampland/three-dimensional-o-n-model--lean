module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply.Formal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Neutral
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Operate

/-! Centering by the formal stationary law is continuous for each
finite coefficient window. The input window is the same window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open Letter.Period.Neutral (term_scalar_unit)
open Letter.Period.Local.Control (Bound size_smul)
open Band.Path (Priced amount)
open Meet.Reading.Orbit.Moment (size size_nonneg)
open Meet.Restart.Layer (unitTest)

variable (s) {p : ℕ}

local notation "e₀" => (embed (unitTest v.estimates) : Test)

theorem reading_priced {M : ℕ} {d : Fin r →₀ ℕ} (hd : d ∈ Jet.box (Fin r) M) :
    Priced v M (fun x => ‖coeff d (reading s.dynamics.Q x)‖) := by
  let G (e : (Fin r →₀ ℕ) × (Fin r →₀ ℕ)) (x : Test) :=
    ‖term e.1 s.dynamics.Q (term e.2 x)‖
  have hG (e) (he : e ∈ antidiagonal d) : Priced v M (G e) :=
    Priced.of_piece (v := v) (F := fun y => ‖term e.1 s.dynamics.Q y‖)
      (second_in_box hd he) (Letter.Period.Local.Control.coefficient s e.1)
  refine (Priced.sum hG).mono fun x => ?_
  rw [reading,value_coeff]
  exact norm_sum_le _ _
theorem constant_priced (M k p : ℕ) :
    Priced v M (fun x => amount v M k p (reading s.dynamics.Q x • e₀)) := by
  let d₀ := size v.fixed k p (unitTest v.estimates).val
  have hs : 0 ≤ d₀ := size_nonneg ..
  refine (Priced.sum (fun d (hd : d ∈ Jet.box (Fin r) M) =>
    (reading_priced s hd).smul hs)).mono fun x => ?_
  unfold amount
  refine sum_le_sum fun d _ => ?_
  rw [term_scalar_unit,size_smul,mul_comm]

theorem center_priced (M k : ℕ) (hp : 2 ≤ p) :
    Priced v M (fun x => amount v M k p (x - reading s.dynamics.Q x • e₀)) := by
  have h : Priced v M (fun x : Test => amount v M k p x) :=
    ⟨k,p,hp,1,zero_le_one,fun x => le_of_eq (one_mul _).symm⟩
  exact (h.add (constant_priced s M k p)).mono fun x => amount_sub v M k hp _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
