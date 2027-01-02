module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Intermediate.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Solver
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Perturb.Unit

/-! At the displaced basepoint, the row derivative and the signed row of the prescribed solution have one common cost on the full unit ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Jet (Fields Laws)
open Actual.Residual (slot)
open Fold.Potential.Perturb (differential functional state)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w y : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j e : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    (p : Fold.Potential.Profile v g w Z D hκ r f S χ)
    [l.NeBot] [FiniteDimensional ℝ X] {ξ : X} {V : Fields X p.q} {T : Laws A X S}
    (b : p.Holds ξ V T)
    (hξ : ‖ξ‖ ≤ 1) (he : Tendsto e l g)

set_option maxHeartbeats 1600000 in
include b hξ he in
theorem row (hy : PositiveScale l y)
    (hr : window y =o[l] fun s => (p.R (e s):ℝ)) (n : ℕ) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      Reverse.Cost (p.q (e s) (p.R (e s))) k k (y s)
        (differential p.F ξ (e s) x n (p.R (e s)) - T (e s) x n (p.R (e s))) := by
  let _ := FiniteDimensional.completeSpace ℝ X
  let P (s k : ℕ) (x : X) :=
    0 < y s → ‖x‖ ≤ 1 → Reverse.Cost (p.q (e s) (p.R (e s))) k k (y s)
      (differential p.F ξ (e s) x n (p.R (e s)) - T (e s) x n (p.R (e s)))
  have ht : Tendsto (fun s => ⌈window y s⌉₊) l atTop := by
    refine tendsto_atTop.mpr fun a => ?_
    filter_upwards [hy.window_top.eventually_ge_atTop a] with s hs
    exact (Nat.cast_le (α := ℝ)).mp (hs.trans (Nat.le_ceil _))
  have hfixed (x : ℕ → X) : ∃ i : ℕ, 2 ≤ i ∧ ∀ᶠ s in l, P s i (x s) := by
    let z (s : ℕ) := if ‖x s‖ ≤ 1 then x s else 0
    have hz : ∀ᶠ s in l, ‖z s‖ ≤ 1 := by
      refine .of_forall fun s => ?_
      unfold z
      split
      · assumption
      simpa only [norm_zero] using (zero_le_one : (0:ℝ) ≤ 1)
    obtain ⟨k,hk,a,ha⟩ :=
      (Fold.Potential.Perturb.corrected p b he hy hr hz hξ one_pos n 1).1
    refine ⟨max k a,hk.trans (le_max_left ..),?_⟩
    filter_upwards [Residual.on_slice.mp ha,hy.large] with s hs hl hys hx
    have hu := hs 0 (by simpa only [Int.natAbs_zero,Nat.cast_zero,one_mul] using
      (zero_le_one.trans hl))
    simp only [functional,state,slot,Int.add_zero,Int.toNat_natCast,pow_one,z,ite_eq_left hx] at hu
    exact hu.mono hys.le (le_max_left ..) (le_max_right ..) le_rfl
  obtain ⟨i,hi,hp⟩ := uniform ht P
    (fun _ _ _ _ hik hp hys hx => (hp hys hx).mono hys.le hik hik le_rfl) hfixed
  refine ⟨i,hi,?_⟩
  filter_upwards [hp,hy.pos] with s hs hys x hx
  exact hs x hys hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Intermediate
end
