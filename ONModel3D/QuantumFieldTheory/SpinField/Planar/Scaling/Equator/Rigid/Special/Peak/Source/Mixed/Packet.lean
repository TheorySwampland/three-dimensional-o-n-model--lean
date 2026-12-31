module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Magnetic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Use one scalar behind the reflecting plane and an arbitrary
magnetic configuration around the opposite center. All positions
are read with the same even integer step count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory NonGaussian Real
open Critical Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Axis.Purity.Insert (Grid)
open Selection.Network.Eliminate.Origin.Outside (turn turn_symm_apply)
open Selection.Network.Mobius.Table (monic)
open Peak.Wall (terminal tendsto_terminal)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Insertion (axisPoint axisSite)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t) {m : ℕ}
    {a : ℝ} {X : ℕ → Observable}

def fields (k : Fin m → Fin 2) : Fin (m+1) → Symbol := Fin.cons none (some ∘ k)

def opposite (a : ℝ) (x : Point 2) : Point 2 := ![x 2,x 1,a-x 0]

def packet (a : ℝ) (z : Config 2 m) : Config 2 (m+1) :=
  Fin.cons (axisPoint (2*a)) (opposite a ∘ z)

def packetSites (a : ℝ) (z : Config 2 m) (i : ℕ) : Fin (m+1) → Site :=
  Fin.cons (axisSite (2*steps t a i)) ((turn (steps t a i)).symm ∘ g.cell i ∘ z)

theorem packet_limit (ha : 0 < a) (z : Config 2 m) :
    Tendsto (fun i => Stress.position (mesh (terminal (t i))) ∘ packetSites g a z i) u
      (𝓝 (packet a z)) := by
  have hn : Tendsto (fun i => terminal (t i)) u atTop := tendsto_terminal.comp g.tends
  have hp := steps_limit g ha
  have hh := double_steps_limit g ha
  refine tendsto_pi_nhds.mpr fun j => ?_
  cases j using Fin.cases with
  | zero =>
    change Tendsto (fun i => Stress.position (mesh (terminal (t i))) (axisSite (2*steps t a i)))
      u (𝓝 (axisPoint (2*a)))
    refine tendsto_pi_nhds.mpr fun k => ?_
    by_cases hk : k = 2
    · subst k
      simp only [axisPoint, Pi.single_eq_same]
      refine (hh.const_mul 2).congr' ?_
      filter_upwards [hn.eventually_gt_atTop 0] with i hi
      simp only [Stress.position, axisSite, Pi.single_eq_same, mesh_val hi, Int.cast_mul,
        Int.cast_ofNat, Int.cast_natCast, div_eq_mul_inv, Nat.cast_mul, Nat.cast_ofNat]
      ring
    simp [Stress.position, axisSite, axisPoint, Pi.single_eq_of_ne hk]
  | succ j =>
    simp only [packet, packetSites, Function.comp_apply, Fin.cons_succ]
    have hc := tendsto_pi_nhds.mp (cell_limit g (z j))
    refine tendsto_pi_nhds.mpr fun k => ?_
    fin_cases k
    · exact hc 2
    · exact hc 1
    refine (hp.sub (hc 0)).congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with i hi
    change (steps t a i : ℝ) / terminal (t i) -
      (mesh (terminal (t i))).val * (g.cell i (z j) 0 : ℝ) =
      (mesh (terminal (t i))).val * (((steps t a i : ℤ) - g.cell i (z j) 0 : ℤ) : ℝ)
    rw [mesh_val hi, Int.cast_sub, Int.cast_natCast, div_eq_mul_inv]
    ring

theorem packet_read (X : ℕ → Observable) (a : ℝ) (k : Fin m → Fin 2) (z : Config 2 m) (i : ℕ) :
    Gap.pairing ν (rotate (steps t a i) (g.read g.cell (monic k z) i))
      (shift (axisSite (2 * steps t a i)) (X i)) =
      calibration g i ^ m * product ν (slots ν t X (fields k)) i (packetSites g a z i) := by
  let tableSites := (turn (steps t a i)).symm ∘ g.cell i
  have he : rotate (steps t a i) (g.read g.cell (monic k z) i) =
      g.read (fun _ => tableSites) (monic k z) i := rfl
  rw [he, Gap.pairing, product, Transfer.productWord, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [grid_monomial, Fin.prod_univ_succ, slots, slot, fields, packetSites,
    Fin.cons_zero, Fin.cons_succ, Function.comp_apply, tableSites]
  change _ * X i (QFTInfra.LatticeMaximalCorrelation.translate _ σ) = _
  ring

theorem Table.packet_limit (A : Table u ν t X) (hP : g.Q ∈ primaryLaws ν g.F g.p)
    (ha : 0 < a) (k : Fin m → Fin 2) {z : Config 2 m} (hz : Function.Injective (packet a z)) :
    Tendsto (fun i => Gap.pairing ν (rotate (steps t a i) (g.read g.cell (monic k z) i))
      (shift (axisSite (2 * steps t a i)) (X i))) u (𝓝 (A.H _ (fields k) (packet a z))) := by
  have hs := (Radial.primary_dimension hν g.raw g.probe hP).1
  have hc := ((calibration_limit g hP hs).mono_left g.large).pow m
  have hl := hc.mul ((A.read (fields k)).moving hz (Mixed.packet_limit g ha z))
  rw [one_pow, one_mul] at hl
  exact hl.congr fun i => (packet_read g X a k z i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
