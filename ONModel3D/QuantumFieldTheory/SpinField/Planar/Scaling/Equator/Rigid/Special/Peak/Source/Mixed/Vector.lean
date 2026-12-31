module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Plate.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Sample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A scalar tested against a magnetic packet is the matrix
element of the actual magnetic operator on the vacuum. No
surjectivity of the magnetic embedding is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed

open Filter MeasureTheory NonGaussian Real
open Critical Stress.Fixed Stress.Fixed.Construction
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Whole Hilbert nested_le origin toWhole family count)
open Selection.Network.Eliminate.Origin.Outside (V)
open Axis.Purity (carry Realizes frame)
open Axis.Purity.Insert (Grid wall_below limit_inner)
open Axis.Dilation
open Selection.Threshold (Fiber)
open Peak.Wall (terminal tendsto_terminal)
open Peak.Wall.Width (Reading)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit)
open Radial.Screen (lifted real_row carry_eq)
open Insertion (axisSite)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} (g : Grid hν u t)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

local notation "Ω" => origin hν (nested_le u hW) g.tends

variable {P : Fiber} {j : P.E → (Hilbert hν (nested_le u hW) g.tends)}
    (hj : Realizes (Reality.plane hν (nested_le u hW) g.tends) P j)
    {X : ℕ → Observable} {x : (Hilbert hν (nested_le u hW) g.tends)} {a ρ : ℝ}

def steps (t : ℕ → ℝ) (a : ℝ) (i : ℕ) := 2 * count t a i

include g

theorem steps_limit (ha : 0 < a) :
    Tendsto (fun i => (steps t a i : ℝ) / terminal (t i)) u (𝓝 a) :=
  Axis.Purity.Plate.count_ratio (tendsto_nat_floor_div_atTop.comp
    (tendsto_exp_atTop.comp g.tends)) ha g.tends

theorem double_steps_limit (ha : 0 < a) :
    Tendsto (fun i => ((2 * steps t a i : ℕ) : ℝ) / terminal (t i)) u (𝓝 (2*a)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using (steps_limit g ha).const_mul 2

open Selection.Network.Mobius.Table (Clean)

open scoped Classical in
set_option maxHeartbeats 800000 in
theorem vector_limit (hx : Scalar u t X) (ha : 0 < a)
    (hr : Reading (frame hν hW g.tends hj) (terminal ∘ t) j X (2*a) x)
    {Z : Selection.Network.Mobius.Table} (hZ : Z ∈ Clean (Metric.ball 0 ρ)) (hρ : 0 < ρ)
    (hd : 16*ρ < a) :
    Tendsto (fun i => Gap.pairing ν (rotate (steps t a i) (g.read g.cell Z i))
      (shift (axisSite (2 * steps t a i)) (X i))) u
      (𝓝 (⟪x,g.op hW g.cell Z a a Ω⟫_ℂ).re) := by
  obtain ⟨z,rfl,hz⟩ := hr
  let q i := 2 * steps t a i
  let v (i : ℕ) : Whole ν := if h : IsBoundedObservable (X i) then V ν (q i) (X i) h else 0
  have hs := double_steps_limit g ha
  have h₁ : ∀ᶠ i in u, (Reality.whole ν).act (v i) = v i := by
    filter_upwards [hx.bounded] with i hi
    unfold v
    rw [dite_eq_left hi, real_row]
  have h₂ : Tendsto (fun i => dist (carry hν (v i))
      (Axis.Purity.reading hν g.tends i (toWhole hν hW g.tends (j z)))) u (𝓝 0) := by
    refine (hz q hs).congr' ?_
    filter_upwards [hx.bounded] with i hi
    unfold v
    rw [dite_eq_left hi, carry_eq]
    rfl
  have heq : Reality.limitAct (Axis.Purity.wholes ν) u (toWhole hν hW g.tends (j z)) =
      toWhole hν hW g.tends (j z) := by
    rw [← Axis.Purity.toWhole_real, hj.fixed]
  obtain ⟨ξ,hξ,he⟩ := lifted hν g.tends heq h₁ h₂
  have hl := limit_inner hν hW g.tends (g.tame g.follows_cell hρ.le hZ hd hd)
    hξ (Plane.toWhole_origin hν hW g.tends).symm
  obtain ⟨_,_,hp⟩ := hx.price
  have hn := tendsto_terminal.comp g.tends
  have hq := (time_order hn (radius_limit hn ha) hs (by linarith)).1
  refine ((Complex.continuous_re.tendsto _).comp hl).congr' ?_
  filter_upwards [he, hx.symmetry, hp a ha, hq, g.inside g.follows_cell hρ.le hZ,
    wall_below g.tends hρ.le hd] with i hi hc hpi hqi hzi hdi
  rw [Function.comp_apply, hi]
  unfold v
  rw [dite_eq_left hpi.1]
  exact vacuum_pair hν hpi.1 (dependsOn_box_mono hqi.le hpi.2.1) hc (g.bounded _ _ _)
    (dependsOn_box_mono ((Nat.le_mul_of_pos_left _ (by decide : 0 < 16)).trans hdi) hzi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed
end
