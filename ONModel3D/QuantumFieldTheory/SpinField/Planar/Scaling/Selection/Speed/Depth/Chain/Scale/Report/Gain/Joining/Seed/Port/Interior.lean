module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Address
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port.Range
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith

/-! At large radii the microscopic energy only reads the short
letters and the true angles in the inner half of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port

open Finset MeasureTheory ProbabilityTheory StatisticalMechanics
open Shield.Raw (Weight Evidence Draw)
open Posterior
open Recovery.Letter (Sensor Word)
open Shield.Frontier (Reads Compare)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ProbabilityTheory

open NonGaussian Carrier
open Joining.Experiment (Layout Rows Prices)
open Shield.Lattice
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root
open Block (width tile region index)
open Recovery.Layer.Band.Tree (child combine)
variable {m L t R s : ℕ} {D : Layout m} {v j x : Site}

variable {A U : Type} [Nonempty A]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure Ω} {q : Reference.Letters A} {κ δ : ℝ} {P : Sensor A 0 L}
    {W : Site → Word A m → ℝ}
    {a a' : D.State A U} {σ τ : Ω}
open Reflect.Trial (rung_centered shifted_spins)

theorem margin (ht : 6*(m+9) ≤ t) (c : ↥(box m))
    (hx : index 0 L x ∈ Trace.window (t/3+1+7) (child m v c)) :
    dist (Shield.Lattice.axis 1 (width m • v)) (loc m L 0 x) ≤ t/2 := by
  refine (near (inner (t := t) c hx)).trans ?_
  have hd : ((2*(t/3+1+7+m+1):ℕ):ℝ) ≤ t := Nat.cast_le.mpr (by omega)
  rw [← Nat.cast_succ]
  rw [Nat.cast_mul,Nat.cast_ofNat] at hd
  linarith only [hd]

set_option maxHeartbeats 600000 in
theorem interior (hp : Reported ν q P κ δ) (ht : 6*(m+9) ≤ t)
    (ha : Seed.read D.input v t a = Seed.read D.input v t a')
    (hs : ∀ x, dist (Shield.Lattice.axis 1 (width m • v)) (loc m L 0 x) ≤ t/2 → σ x = τ x) :
    Reading.energy ν P W v (t/3) (D.input a) σ =
      Reading.energy ν P W v (t/3) (D.input a') τ := by
  have hv : D.input a v = D.input a' v := by
    have he := congrFun ha ⟨0,Critical.mem_box_norm.mpr (by rw [norm_zero]; exact Nat.cast_nonneg _)⟩
    change D.input a (v+0) = D.input a' (v+0) at he
    simpa only [add_zero] using he
  rw [Reading.energy,Reading.energy,hv]
  refine congrArg (_ + ·) (sum_congr rfl fun c _ => ?_)
  let H := rung P (level ν L (gen L)) (t/3)
  let i := child m v c
  have he : H (Reference.shift i (Reading.unpack (D.input a))) =
      H (Reference.shift i (Reading.unpack (D.input a'))) := by
    apply (rung_centered hp _).letters
    intro j hj
    apply entry ha
    exact (inner (t := t) c ((mem_move i j).mpr hj)).trans (Nat.cast_le.mpr (by omega))
  exact (congrFun he _).trans ((rung_centered hp _).spins _ (shifted_spins i
    fun x hx => hs _ (margin ht c hx)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Port
end
