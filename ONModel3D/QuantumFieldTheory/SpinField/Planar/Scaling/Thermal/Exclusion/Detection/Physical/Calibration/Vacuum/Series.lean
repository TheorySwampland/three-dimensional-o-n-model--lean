module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Projection.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Closure

/-! Distances of finite linear combinations of representatives
converge to the physical distances. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (Hilbert nested nested_le realize)
open Equator.Plane.Bridge (Config)
open Equator.Rigid.Special.Axis.Dilation.Reality
open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Positive.Cross.Plane (State)
open Positive.Disk.Cone (Realizes Member)
open scoped Topology InnerProductSpace ComplexConjugate

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    {hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop} {t : ℕ → ℝ} {ht : Tendsto t U atTop}

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "Θ" => plane hν (nested_le U hW) ht
local notation "J" => realize hν (nested_le U hW) ht
local notation "V" => nested U W

variable {P : Fiber} {F : Frame P (U : Filter ℕ)}
    {j : P.E → Hilbert hν (nested_le U hW) ht}

variable {I : Type} [Fintype I] {v : I → ℕ → State} {x : I → P.E}

theorem realizes_sum (hv : ∀ k, Realizes F (v k) (x k)) :
    Realizes F (fun i => ∑ k, v k i) (∑ k, x k) := by
  classical
  suffices ∀ s : Finset I, Realizes F (fun i => ∑ k ∈ s, v k i) (∑ k ∈ s, x k) from
    this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [Realizes]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hv k).add ih

theorem sum_bound (hv : ∀ k, Member F (v k)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i in U, ∑ k, ‖v k i‖ ≤ B := by
  choose b hb he using fun k => (hv k).bounded
  refine ⟨∑ k, b k,Finset.sum_nonneg fun k _ => hb k,?_⟩
  filter_upwards [eventually_all.mpr he] with i hi
  exact Finset.sum_le_sum fun k _ => hi k

theorem distance_limit (c : Coordinates (P := P) hν hW ht F j)
    (hj : Equator.Rigid.Special.Axis.Purity.Realizes (Θ) P j)
    {o : P.E} (ho : j o = Plane.origin hν (nested_le U hW) ht)
    (hv : ∀ k, Realizes F (v k) (x k)) (C : ℝ) :
    Tendsto (fun i => dist Positive.Disk.origin (C • ∑ k, v k i)) U
      (𝓝 ‖Ultra.vector V Wave.state - (C : ℂ) • ∑ k, J (j (x k))‖) := by
  have h := Projection.distances (c.vacuum ho) ((realizes_sum hv).scale C)
  let L : P.E →+ H := AddMonoidHom.mk' j hj.add
  have he : j (o - C • ∑ k, x k) = j o - (C : ℂ) • ∑ k, j (x k) := by
    rw [show j (o - C • ∑ k, x k) = j o - j (C • ∑ k, x k) from map_sub L _ _,
      hj.smul,show j (∑ k, x k) = ∑ k, j (x k) from map_sum L x Finset.univ]
  have hd : dist o (C • ∑ k, x k) =
      ‖Ultra.vector V Wave.state - (C : ℂ) • ∑ k, J (j (x k))‖ := by
    rw [dist_eq_norm,← hj.norm,← (J).norm_map,he,ho,map_sub,map_smul,map_sum,Plane.realize_origin]
  rw [hd] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Vacuum
end
