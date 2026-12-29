module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Multiply.Formal
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Product.Path.Reading
import Mathlib.Tactic.Linarith

/-! Keep the formal output throughout the path. Each adjacent
representative differs by the transported actual splitting defect. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product

open Critical Reference Module
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Mark
open LocalTest (regular)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Band.Path (amount placed placed_digit walk walk_zero walk_succ)
open Digit.Hole (digit)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "S" => shiftMap v.fixed v.homogeneous
variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

theorem representative_congr {x y : Test} (h : Agrees a M x y) :
    representative a M x = representative a M y := by
  apply Series.ext
  intro d
  rw [term_representative, term_representative, ← sub_eq_zero,
    ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  rw [map_sub, Slice.dual (a.eval M) (a.eval_tail M), Slice.dual (a.eval M) (a.eval_tail M),
    h L, sub_self]

theorem representative_sub (x y : Test) :
    representative a M (x - y) = representative a M x - representative a M y := by
  apply Series.ext
  intro d
  rw [map_sub, term_representative, term_representative, term_representative, Slice.read_sub]

theorem representative_amount_diff (k : ℕ) {p : ℕ} (hp : 2 ≤ p) (x y : Test) :
    |amount v M k p (representative a M y) - amount v M k p (representative a M x)| ≤
      amount v M k p (representative a M (x - y)) := by
  let X := representative a M x
  let Y := representative a M y
  have hX : amount v M k p X ≤ amount v M k p (X - Y) + amount v M k p Y := by
    simpa only [sub_add_cancel] using amount_add v M k hp (X - Y) Y
  have hY : amount v M k p Y ≤ amount v M k p X + amount v M k p (X - Y) := by
    simpa only [sub_sub_cancel] using amount_sub v M k hp X (X - Y)
  rw [representative_sub]
  change |amount v M k p Y - amount v M k p X| ≤ amount v M k p (X - Y)
  exact abs_le.mpr ⟨by linarith only [hX], by linarith only [hY]⟩

def outputStage (s : Setup v r) (J : List (Fin q)) (f : Fin q → Test)
    (x : Fin q → Site) (c : Site) (n t : ℕ) : Test :=
  ((posterior s) ^ (n - t))
    (groupedSeries s J (fun i => walk s (x i+c) t (f i)) (placed m c t x))

theorem output_stage_zero (s : Setup v r) (J : List (Fin q)) (f : Fin q → Test)
    (x : Fin q → Site) (c : Site) (n : ℕ) :
    outputStage s J f x c n 0 =
      ((posterior s) ^ n) (groupedSeries s J f (fun i => x i+c)) := by
  simp only [outputStage, Nat.sub_zero, walk_zero]
  rfl

theorem output_stage_last (J : List (Fin q)) (f : Fin q → Test)
    (x : Fin q → Site) (c : Site) (n : ℕ) :
    Agrees a M (outputStage s J f x c n n)
      (groupedSeries s J (fun i => representative a M (walk s (x i+c) n (f i))) (placed m c n x)) := by
  rw [outputStage, Nat.sub_self, pow_zero, one_apply_eq_self]
  exact group_agrees a M J fun i =>
    (representative_agrees a M (walk s (x i+c) n (f i))).symm.map (linear (S (placed m c n x i)))

theorem output_stage_step (J : List (Fin q)) (f : Fin q → Test)
    (x : Fin q → Site) (c : Site) {n t : ℕ} (ht : t < n) :
    Agrees a M (outputStage s J f x c n t - outputStage s J f x c n (t+1))
      (((posterior s) ^ (n - (t+1)))
        (stepError s J (fun i => pathInput a M (x i+c) t (f i)) (placed m c (t+1) x))) := by
  let g (i : Fin q) := pathInput a M (x i+c) t (f i)
  let y := placed m c (t+1) x
  have h₁ : Agrees a M
      (groupedSeries s J (fun i => walk s (x i+c) t (f i)) (placed m c t x))
      (groupedSeries s J g (fun i => width m • y i)) := by
    apply group_agrees
    intro i
    have h := (representative_agrees a M (walk s (x i+c) t (f i))).symm.map
      (linear (S (placed m c t x i)))
    have he : linear (S (width m • y i)) (g i) =
        linear (S (placed m c t x i)) (representative a M (walk s (x i+c) t (f i))) := by
      dsimp only [y, g, pathInput]
      rw [series_shift_add, placed_digit]
    rwa [he]
  have h₂ : Agrees a M
      (groupedSeries s J (fun i => walk s (x i+c) (t+1) (f i)) y)
      (groupedSeries s J (fun i => posterior s (g i)) y) := by
    apply group_agrees
    intro i
    rw [walk_succ]
    exact (((representative_agrees a M (walk s (x i+c) t (f i))).symm.map
      (linear (S (digit m t (x i+c))))).map (posterior s)).map (linear (S (y i)))
  rw [outputStage, outputStage, show n - t = n - (t+1) + 1 by omega, pow_succ,
    mul_apply_eq_comp, stepError]
  simpa only [map_sub] using (((h₁.map (posterior s)).sub h₂).map ((posterior s) ^ (n - (t+1))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Product
end
