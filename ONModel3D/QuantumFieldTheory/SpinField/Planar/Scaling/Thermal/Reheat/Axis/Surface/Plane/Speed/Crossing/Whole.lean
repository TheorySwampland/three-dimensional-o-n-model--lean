module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Heat.Sandwich
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Projection

/-! Pass to genuine whole-plane readings before increasing the spatial scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (count speed speed_pos speed_limit rowOn Framed nested nested_le)
open Lower.Crossing (R R_pos R_nat R_row R₀ R_atTop speed_lt_R)

open Frequency (displacedSample)
open Light.Plane (eventually_nested)

variable {t : ℕ → ℝ}
    {W : Ultrafilter (ℕ × ℕ)} {U : Ultrafilter ℕ}

def wholeSample (b : ℕ → Band) (t : ℕ → ℝ)
    (W : Ultrafilter (ℕ × ℕ)) (X Y : operators Light.Wave.Layer)
    (ξ η : sections (family b)) (s i : ℕ) (j : ℤ) : ℂ :=
  displacedSample (step (b i)) ((Edge.genuine b W X).val i) ((Edge.genuine b W Y).val i)
    (ξ.val i) (η.val i) (s * (⌊Real.exp (t i) / 2⌋₊ + 1)) j

variable (b : ℕ → Band)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {X Y : operators Light.Wave.Layer} {i : ℕ} {B : Finset UniqueCFT.Entropy.Sweep.Site}

include hW in
theorem sample_forward_limit (hX : rowOn W X i B) (ξ η : sections (family b))
    (s : ℕ) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun q : ℕ × ℕ => latticeSample b t X Y (push b ξ) (push b η) s (i, q) (j : ℤ))
      W (𝓝 (wholeSample b t W X Y ξ η s i (j : ℤ))) := by
  let L : ℕ := s * (⌊Real.exp (t i) / 2⌋₊ + 1)
  simpa only [latticeSample, wholeSample, speed, displacedSample, Int.natCast_nonneg,
    ite_true, Int.natAbs_natCast, push_apply, Edge.genuine_apply, L] using
    Edge.Heat.forward_limit (b i) hW hX Y (ξ.val i) (η.val i) (L - j) L j hj

include hW in
theorem sample_reverse_limit (hX : rowOn W X i B) (ξ η : sections (family b))
    (s : ℕ) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun q : ℕ × ℕ => latticeSample b t X Y (push b ξ) (push b η) s (i, q) (-(j : ℤ)))
      W (𝓝 (wholeSample b t W X Y ξ η s i (-(j : ℤ)))) := by
  let L : ℕ := s * (⌊Real.exp (t i) / 2⌋₊ + 1)
  have hneg : ¬ 0 ≤ -(j : ℤ) := by omega
  simpa only [latticeSample, wholeSample, speed, displacedSample, ite_eq_right hneg,
    Int.natAbs_neg, Int.natAbs_natCast, push_apply, Edge.genuine_apply, L] using
    Edge.Heat.reverse_limit (b i) hW hX Y (ξ.val i) (η.val i) L (L - j) j hj

include hW in
theorem sample_close (hX : ∀ᶠ i in U, ∃ B, rowOn W X i B)
    (ξ η : sections (family b)) (s : ℕ) (a δ : ℝ) :
    ∀ᶠ p in nested U W, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ a * R t p →
      ‖latticeSample b t X Y (push b ξ) (push b η) s p (j : ℤ) -
        wholeSample b t W X Y ξ η s p.1 (j : ℤ)‖ ≤ Real.exp (-δ * R t p) ∧
      ‖latticeSample b t X Y (push b ξ) (push b η) s p (-(j : ℤ)) -
        wholeSample b t W X Y ξ η s p.1 (-(j : ℤ))‖ ≤ Real.exp (-δ * R t p) := by
  apply eventually_nested.mpr
  filter_upwards [hX] with i hi
  obtain ⟨B, hB⟩ := hi
  let N : ℕ := ⌈a * R₀ t i⌉₊
  let ε : ℝ := Real.exp (-δ * R₀ t i)
  have hε : 0 < ε := Real.exp_pos _
  have hl (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ∀ᶠ q : ℕ × ℕ in W,
        ‖latticeSample b t X Y (push b ξ) (push b η) s (i, q) (j : ℤ) -
          wholeSample b t W X Y ξ η s i (j : ℤ)‖ ≤ ε ∧
        ‖latticeSample b t X Y (push b ξ) (push b η) s (i, q) (-(j : ℤ)) -
          wholeSample b t W X Y ξ η s i (-(j : ℤ))‖ ≤ ε := by
    have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
    filter_upwards
      [Metric.tendsto_nhds.mp (sample_forward_limit (t := t) (Y := Y) b hW hB ξ η s hj') ε hε,
       Metric.tendsto_nhds.mp (sample_reverse_limit (t := t) (Y := Y) b hW hB ξ η s hj') ε hε]
      with q hf hr
    exact ⟨(by simpa only [dist_eq_norm] using hf.le),
      (by simpa only [dist_eq_norm] using hr.le)⟩
  filter_upwards [(eventually_all_finset (Finset.Icc 1 N)).mpr hl] with q hq j hj hjr
  rw [R_row] at hjr ⊢
  have hjN : j ≤ N := Nat.cast_le.mp (hjr.trans (Nat.le_ceil _))
  exact hq j (Finset.mem_Icc.mpr ⟨hj, hjN⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
