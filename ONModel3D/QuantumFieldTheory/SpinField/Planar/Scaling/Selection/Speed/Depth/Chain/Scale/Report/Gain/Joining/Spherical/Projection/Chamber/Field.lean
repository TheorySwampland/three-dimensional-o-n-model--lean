module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Chamber.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Sheet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Canvas

/-! The signed tower sheets use the actual active supports, with a
bounded port only at the singleton fibers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Chamber

open Atlas (Cell)
open Projection.Carrier (State)
open Pressure.Grid (canvas)
open Tower
open scoped Classical

variable {W E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace W] {ε H k a : ℝ} {n b m : ℕ} (ha : 0 ≤ a)
    (A : ∀ n, Cell n → W →L[ℝ] sheet ε)
    (hA : ∀ n i, ‖A n i‖ ≤ H) (hk : 1+H ≤ k)

local notation "C" => State W (sheet ε)
local notation "V" => Pressure.Grid.Body

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def field (n : ℕ) : Tower.Sheet C k n where
  c := canvas n ha
  G _ := C
  u := port (A n) (hA n) hk

variable (o : Projection.Section E (Carrier.State W (sheet ε))) (z : ℝ)

def slope (T : ∀ n, V (n*b) ha E →L[ℝ] V n ha E) :
    ∀ n, (field ha A hA hk (n*b)).V →L[ℝ] (field ha A hA hk n).V :=
  fun n => reduce (canvas (n*b) ha) (canvas n ha) o (T n) z

def inclusion (n : ℕ) : (field ha A hA hk n).V →L[ℝ] V n ha E :=
  (lift (canvas n ha) o).push

theorem inclusion_norm (ho : ∀ y, ‖o.push y‖ = ‖y‖) (hq : ∀ y, ‖o.pull y‖ ≤ ‖y‖)
    (x : (field ha A hA hk n).V) : ‖inclusion ha A hA hk o n x‖ = ‖x‖ :=
  lift_norm _ o ho hq x

theorem singleton (T : ∀ n, V (n*b) ha E →L[ℝ] V n ha E)
    {i : Cell (n*b)} {j : Cell n} {D : E →L[ℝ] E}
    (h : ∀ y, T n ((canvas (n*b) ha).inject ℝ (fun _ => E) {i} y) =
      (canvas n ha).inject ℝ (fun _ => E) {j} (D y)) (x : C) :
    let g := field ha A hA hk
    slope ha A hA hk o z T n
      ((g (n*b)).c.inject ℝ _ {i} ((g (n*b)).u.pack i x)) =
      (g n).c.inject ℝ _ {j} ((g n).u.pack j
        (localMap (A (n*b)) (A n) i j (z • o.part D) x)) := by
  change reduce (canvas (n*b) ha) (canvas n ha) o (T n) z
    ((canvas (n*b) ha).inject ℝ (fun _ => C) {i} (pack (A (n*b)) i x)) =
      (canvas n ha).inject ℝ (fun _ => C) {j} (pack (A n) j _)
  rw [point o z D h,localMap_apply]

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
