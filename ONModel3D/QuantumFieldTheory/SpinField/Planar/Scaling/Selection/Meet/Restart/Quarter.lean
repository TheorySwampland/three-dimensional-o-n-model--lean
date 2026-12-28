module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Chains
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Shift
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.Tactic.Positivity

/-! Translation of actual restart trees allows the one-step
comparison to use a single squared distance at the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged

open MeasureTheory Filter Critical NonGaussian StatisticalMechanics
open Recovery.Letter Recovery.Layer.Band
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r : ℕ} {f : Piece.Row q r → RealTest} {R : Tag.Vector (Piece.Row q r) → Law A}
    {e : Tag.Gain} {ε d Δ : ℝ} (h : Tag.Fits ν ε f R e d)
    (ψ : RealTest) (freq : ℝ) (g : J → RealTest) (m : ℕ) (z t : ℝ) (n L : ℕ)

theorem gap_all (hν : IsFreeBoundaryState betaChi ν) (i : Site) :
    (∫ σ, ((longer h ψ freq g m z t n L).distance
      (shorter h ψ freq g m z t n L) i σ)^2 ∂ν.toMeasure) = gap h ψ freq g m z t n L := by
  let T := Tag.update ψ f R e freq g m z t
  have hT (i : Site) : T i = T 0 := rfl
  have hu (N : ℕ) := Recovery.Letter.Restart.ideal ν ψ f R h.continuous e freq N
  have hs := (hu (combine m L)).iterate hT n
  have hl := ((hu L).iterate hT 0).iterate hT n
  exact hl.square hs (Threshold.state_of_free hν).stationary i

theorem gap_nonneg : 0 ≤ gap h ψ freq g m z t n L :=
  integral_nonneg fun _ => sq_nonneg _

theorem gap_le : gap h ψ freq g m z t n L ≤ 4 := by
  let P := longer h ψ freq g m z t n L
  let Q := shorter h ψ freq g m z t n L
  have he := ((P.distance_test Q 0).mul (P.distance_test Q 0)).mean ν.toMeasure
  exact (le_abs_self _).trans (by simpa only [gap,sq,show (2:ℝ)*2 = 4 by norm_num] using he)

theorem mean_gap (hν : IsFreeBoundaryState betaChi ν) (i : Site) :
    (∫ σ, distance (row h ψ freq g m z t L (n+1))
      (row h ψ freq g m z t (combine m L) n) i σ ∂ν.toMeasure)^2 ≤ gap h ψ freq g m z t n L := by
  let P := longer h ψ freq g m z t n L
  let Q := shorter h ψ freq g m z t n L
  have hx : MemLp (P.distance Q i) 2 ν.toMeasure :=
    MemLp.of_bound (P.distance_test Q i).1.aestronglyMeasurable 2
      (.of_forall fun σ => (Real.norm_eq_abs _).le.trans ((P.distance_test Q i).2 σ))
  have he := (Stiffness.Stem.sq_integral_le hx).trans_eq (gap_all h ψ freq g m z t n L hν i)
  simpa only [P,Q,shorter,Sensor.distance,longer_read,distance] using he

variable {t}

theorem quarter (hν : IsFreeBoundaryState betaChi ν) (hΔ : Δ < 3/4) (ht : 0 < t) :
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ n L : ℕ, ∀ η : ℝ, idealLoss h ψ freq g m z t n L ≤ gap h ψ freq g m z t n L/16 + η →
        gap h ψ freq g m z t (n+1) L ≤ gap h ψ freq g m z t n L/4 + 2*η := by
  filter_upwards [Noise.contract hΔ h.analytic e freq ht ψ f g] with k hk y n L η he
  have hp := longer_aligned h ψ freq g k y t n L
  have hq := shorter_aligned h ψ freq g k y t n L
  let D := Real.sqrt (gap h ψ freq g k y t n L)
  have hD : D^2 = gap h ψ freq g k y t n L := Real.sq_sqrt (gap_nonneg ..)
  rw [next,← hD]
  exact hk (d := D) (ε := η) hp hq
    (fun i => (gap_all h ψ freq g k y t n L hν i).trans hD.symm |>.le) 0
    (by rw [hD]; exact he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Tagged
