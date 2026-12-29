module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Representative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Path.Placement.Estimate

/-! At every ready stage, the representative and its next local digit
shift have a common finite-window price at the path's energy rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Finset
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (Jet)
open Digit.Hole (ShiftedTail digit digit_mem)
open Band.Path (amount amount_mono amount_nonneg Growth pathRate pathRate_nonneg Ready walk)
open Band (Spectrum)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [Nonempty A] {Q : FieldLaw 2} {Δ T γ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
  {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)

local notation "Coordinates" => StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F

def pathInput (a : Coordinates) (M : ℕ) (u : Site) (t : ℕ) (x : Test) : Test :=
  linear (shiftMap v.fixed v.homogeneous (digit m t u)) (representative a M (walk s u t x))

theorem pathInput_bound (V : Spectrum s T) (a : Coordinates) (M : ℕ)
    (hs : ShiftedTail v) (hγ : γ ≤ T)
    (D k : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    ∃ N l q : ℕ, 2 ≤ q ∧ ∃ C ≥ (0:ℝ),
      ∀ u t x, Ready m D u t → V.Above a M γ x →
        amount v M k p (pathInput a M u t x) + amount v M k p (representative a M (walk s u t x)) ≤
          pathRate m γ N t*(C*amount v M l q x) := by
  let Y (u : Site) (t : ℕ) (x : Test) := representative a M (walk s u t x)
  let Z := (4*2^k:ℝ)*((m:ℝ)+2)^(k+1)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hsum : Growth v M ((width m:ℝ)^(-γ)) (V.allowed a M γ D)
      (fun u t x => amount v M (k+1) p (Y u t x)) := by
    unfold amount
    refine Growth.sum (Spectrum.rate_positive v γ) ?_
    intro c _
    simpa only [Y,term_representative,Spectrum.trace] using
      V.trace_sized a M hs hγ D (coordinate a M c) (k+1) p hp
  obtain ⟨N,G,⟨l,q,hq,C,hC,hG⟩,_,h⟩ := hsum
  refine ⟨N,l,q,hq,(Z+1)*C,mul_nonneg (add_nonneg hZ zero_le_one) hC,?_⟩
  intro u t x hr hx
  have hy : amount v M (k+1) p (Y u t x) ≤ pathRate m γ N t*(C*amount v M l q x) :=
    (h u t x ⟨hx,hr⟩).trans (mul_le_mul_of_nonneg_left (hG x) (pathRate_nonneg m γ N t))
  have hd : ‖digit m t u‖ ≤ (m:ℝ) := mem_box_norm.mp (digit_mem m t u)
  have hd' : 4*2^k*(‖digit m t u‖+2)^(k+1) ≤ Z :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add hd le_rfl) _)
      (by positivity)
  have hshift : amount v M k p (pathInput a M u t x) ≤ Z*amount v M (k+1) p (Y u t x) :=
    (shift_amount v M k hp (digit m t u) (Y u t x)).trans
      (mul_le_mul_of_nonneg_right hd' (amount_nonneg (k+1) p _))
  calc
    _ ≤ Z*amount v M (k+1) p (Y u t x)+amount v M (k+1) p (Y u t x) :=
      add_le_add hshift (amount_mono hp le_rfl (Nat.le_succ k) _)
    _ = (Z+1)*amount v M (k+1) p (Y u t x) := by ring
    _ ≤ (Z+1)*(pathRate m γ N t*(C*amount v M l q x)) :=
      mul_le_mul_of_nonneg_left hy (add_nonneg hZ zero_le_one)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
