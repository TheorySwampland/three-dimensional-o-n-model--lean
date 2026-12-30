module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Neighbour.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Truncation
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Axial.Truncation
import Mathlib.Tactic.Linarith

/-! Simultaneously approximate a finite list of displaced samples by
one genuine digit matrix at each end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (rowOn)

open UniqueCFT.Entropy
open Light.Frequency (displacedSample)
open Lower.Crossing (sample_weak_first sample_weak_second)

theorem truncate_samples (β : Band) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {i : ℕ} {B C : Finset Sweep.Site} {X Y : Light.Ultra.operators Light.Wave.Layer}
    (hX : rowOn W X i B) (hY : rowOn W Y i C)
    {K L : ℝ} (hK : ∀ p, ‖X.val p‖ ≤ K) (hL : ∀ p, ‖Y.val p‖ ≤ L)
    (x y : Whole β) (M N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P Q : Whole β →L[ℂ] Whole β, Edge.Fixed β B K P ∧ Edge.Fixed β C L Q ∧
      ∀ j : ℤ, j.natAbs ≤ M →
        ‖displacedSample (step β) P Q x y N j -
          displacedSample (step β) (Edge.rowWeak β W i X) (Edge.rowWeak β W i Y) x y N j‖ ≤ ε := by
  obtain ⟨T, hT, ht⟩ := Edge.truncations β hW hX hK
  obtain ⟨S, hS, hs⟩ := Edge.truncations β hW hY hL
  have hTlim := Edge.truncated_weak β hW hK ht (fun d => Edge.Fixed.bound β (hT d))
  have hSlim := Edge.truncated_weak β hW hL hs (fun d => Edge.Fixed.bound β (hS d))
  have choose_depth {f : ℕ → ℤ → ℂ} {g : ℤ → ℂ}
      (hf : ∀ j, Tendsto (fun d => f d j) atTop (𝓝 (g j))) :
      ∃ d : ℕ, ∀ j : ℤ, j.natAbs ≤ M → ‖f d j - g j‖ ≤ ε/2 := by
    let J := Finset.Icc (-(M : ℤ)) (M : ℤ)
    have hsmall (j : ℤ) (_ : j ∈ J) : ∀ᶠ d in atTop, ‖f d j - g j‖ ≤ ε/2 :=
      (Metric.tendsto_nhds.mp (hf j) (ε/2) (half_pos hε)).mono
        fun _ h => by simpa only [dist_eq_norm] using h.le
    obtain ⟨d, hd⟩ := ((eventually_all_finset J).mpr hsmall).exists
    refine ⟨d, fun j hj => hd j ?_⟩
    have hj' : |j| ≤ (M : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hj
    exact Finset.mem_Icc.mpr (abs_le.mp hj')
  obtain ⟨p, hp⟩ := choose_depth fun j =>
    sample_weak_first hTlim (step β) (Edge.rowWeak β W i Y) x y N j
  obtain ⟨q, hq⟩ := choose_depth fun j => sample_weak_second hSlim (step β) (T p) x y N j
  refine ⟨T p, S q, hT p, hS q, fun j hj => ?_⟩
  calc
    _ ≤ ‖displacedSample (step β) (T p) (S q) x y N j -
          displacedSample (step β) (T p) (Edge.rowWeak β W i Y) x y N j‖ +
        ‖displacedSample (step β) (T p) (Edge.rowWeak β W i Y) x y N j -
          displacedSample (step β) (Edge.rowWeak β W i X) (Edge.rowWeak β W i Y) x y N j‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ ε := by linarith only [hq j hj, hp j hj]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
