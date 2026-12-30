module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Back
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Limit

/-! Compress first to a fixed digit depth and use the summable tail
to obtain strong convergence on every cylinder of a fixed row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane (Bit data block layer block_mono)
open Equator.Plane.Bridge (Config Row hit)
open Length (Band)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open scoped Topology InnerProductSpace

open Light.Plane (rowOn atom)
open Light.Edge (budget Reduced eventually_bits eventually_row avoid limit_of_balls
  row_reduced tendsto_budget)
open scoped Matrix.Norms.L2Operator

variable (β : Band)
local notation "ρ" => (XY.freeState β)

variable {B : Finset Sweep.Site} {i : ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {X : Ultra.operators Wave.Layer} {K : ℝ}

theorem rowImage_eq (X : Ultra.operators Wave.Layer)
    (i : ℕ) (x : Whole β) (q : ℕ × ℕ) :
    rowImage β X i x q = back β (i,q) (X.val (i,q) (restrict β (i,q) x)) := rfl

theorem row_back
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hK : ∀ p, ‖X.val p‖ ≤ K) {s : Finset Bit} (z : Row s)
    {d : ℕ} (hd : ∀ j ∈ s, j.2 < d)
    (N : ℕ × ℕ → Matrix (Row (block d B)) (Row (block d B)) ℂ)
    (hN : ∀ q, ‖N q‖ ≤ K)
    (h : ∀ᶠ q in W, Reduced B d (i,q) K (X.val (i,q)) (Light.Edge.Coarse.act (block d B) (N q) (i,q))) :
    ∀ᶠ q in W, ‖rowImage β X i (atom ρ z) q -
      back β (i,q) (Light.Edge.Coarse.act (block d B) (N q) (i,q) (restrict β (i,q) (atom ρ z)))‖ ≤
        2*K*‖restrict β (i,q) (atom ρ z) - sampleAtom β (i,q) z‖ + 4*K*budget B d := by
  filter_upwards [h,eventually_bits hW s i] with q hq hs
  have hk := (norm_nonneg _).trans (hN q)
  rw [rowImage_eq]
  have hh := reduced_back β hk hq (smooth_cylinder β hs z hd)
  exact back_replace β (i,q) (X.val (i,q)) (Light.Edge.Coarse.act (block d B) (N q) (i,q))
    (hK (i,q)) ((Light.Edge.Coarse.act_bound (N q) (i,q)).trans (hN q))
    (restrict β (i,q) (atom ρ z)) (sampleAtom β (i,q) z) hh
set_option maxHeartbeats 540000 in
theorem row_atom
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) {s : Finset Bit} (z : Row s) :
    ∃ y, Tendsto (rowImage β X i (atom ρ z)) W (𝓝 y) := by
  obtain ⟨C,hC⟩ := X.property
  have hb : Tendsto (fun d => 4*C*budget B d) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_budget B).const_mul (4*C)
  refine limit_of_balls fun ε hε => ?_
  obtain ⟨d,hd,hsmall⟩ := ((avoid s).and (hb.eventually_lt_const hε)).exists
  obtain ⟨N,hN,hred⟩ := row_reduced hW hX hC d
  obtain ⟨M,_,hT⟩ := Coarse.vary β i hW N hN
  let T := digit β (block d B) M
  let x := atom ρ z
  refine ⟨step β (T x),?_⟩
  let y (q : ℕ × ℕ) := back β (i,q)
    (Light.Edge.Coarse.act (block d B) (N q) (i,q) (restrict β (i,q) x))
  have h₁ : Tendsto (fun q => 2*C*‖restrict β (i,q) x - sampleAtom β (i,q) z‖ +
      4*C*budget B d) W (𝓝 (4*C*budget B d)) := by
    simpa only [Function.comp_def,mul_zero,zero_add] using
      ((((atom_limit β (pure i) z).comp (eventually_row hW i)).const_mul (2*C)).add_const
        (4*C*budget B d))
  have h₂ : Tendsto y W (𝓝 (step β (T x))) :=
    (step β).continuous.continuousAt.tendsto.comp (hT x).2
  have he := h₁.add (tendsto_iff_norm_sub_tendsto_zero.mp h₂)
  rw [add_zero] at he
  filter_upwards [he.eventually_lt_const hsmall,row_back β hW hC z hd N hN hred] with q hq hq'
  exact (norm_sub_le_norm_sub_add_norm_sub _ (y q) _).trans_lt
    ((add_le_add hq' le_rfl).trans_lt hq)

theorem row_strong (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (hX : rowOn W X i B) (x : Whole β) :
    Tendsto (rowImage β X i x) W (𝓝 (step β (rowWeak β W i X x))) := by
  obtain ⟨z,hz⟩ := rowImage_limit_of_atoms β W X i (fun _ y => row_atom β hW hX y) x
  rwa [← rowImage_limit β W i X x hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge
end
