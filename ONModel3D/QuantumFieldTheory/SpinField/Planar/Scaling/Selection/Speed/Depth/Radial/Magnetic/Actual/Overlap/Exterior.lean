module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Wall
import Mathlib.Tactic.Linarith

/-! Add a bounded exterior correction to every masked energy.
The correction is invisible to the interior test on each annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Meet.Reading (Hilbert)
open Meet.Taylor (table)
open Real (exp)
open Actual.Update (Layers)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {q : Letters A} {hq : ∀ S x, 0 < entries q S x}
    {hh : Homogeneous q} {m s n a N k d : ℕ} {δ D b M : ℝ}
    {H V : Layers A}

def ridge (P : Precision) (J : Word A N → ℝ) (x : Word A N) :=
  Spin.cut (2*P.H^4) (J x)

theorem exterior (hq : ∀ S x, 0 < entries q S x)
    (hk : 2 ≤ k) (hδ : 0 < δ) (hD : D ≤ P.H)
    (hV : Decays q ((P.reserve+1)*k) δ D V)
    (hH : Decays q ((P.reserve+1)*k) δ D H)
    (hb : 0 < b) (hM : M*exp (-(b*s)) ≤ P.E)
    (he : exp (-(δ*s)) ≤ P.E) (hs : 1 ≤ s) (hw : Within P N)
    (ha : n+s+1 ≤ 3*N/4) (hN : s ≤ N/16)
    (hZ : Couple.Shifts hh k b M (summed q V - summed q H)) :
    ∃ J : Word A N → ℝ, Outside n J ∧ (∀ x, |J x| ≤ 2*P.H^4) ∧
      Moment (table q hq (box N)) k (P.err 5)
        (fun x => energy V N x - (energy (stub P H s) N x + J x)) := by
  have hk' : 0 < k := by omega
  obtain ⟨J,hJ,hB⟩ := wall hq hk hδ hD hV hH hb hM he hs hw ha (by omega) hZ
  refine ⟨ridge P J,fun x y e => congrArg (Spin.cut (2*P.H^4)) (hJ x y e),
    fun x => Spin.cut_bound (mul_nonneg (by norm_num) (P.pow_pos 4).le) _,?_⟩
  have hr : Moment (table q hq (box N)) k (3*P.err 4)
      (fun x => energy (stub P V s) N x - energy (stub P H s) N x - ridge P J x) := by
    refine hB.dom fun x => ?_
    have hc : |energy (stub P V s) N x - energy (stub P H s) N x| ≤ 2*P.H^4 := by
      rw [two_mul]
      exact (abs_sub ..).trans (add_le_add (energy_bound hw V s x) (energy_bound hw H s x))
    refine (cut_distance (y := J x) hc).trans ?_
    rw [energy_cells P V hN,energy_cells P H hN]
    exact le_rfl
  have hE := energy_error hq hh hk' hδ hD hV he hw
  refine ((hE.add hr hk').mono ?_).dom ?_
  · refine le_trans ?_ (P.err_increase (show (8:ℝ) ≤ 256 by norm_num) 4)
    linarith only [P.err_mono (by decide : 3 ≤ 4)]
  intro x
  exact le_of_eq (congrArg abs (by abel))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
