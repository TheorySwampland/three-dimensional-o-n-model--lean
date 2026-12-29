module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.LatticeSample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Nested
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Edge.Heat.Sandwich

/-! The integer transfer coefficients converge within each row to the
whole-plane coefficients. Finitely many samples can be controlled together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter MeasureTheory
open Light (Index)
open Light.Plane (family nested eventually_nested push push_apply rowOn speed step)
open Light.Ultra
open Light.Frequency (displacedSample)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {t : ℕ → ℝ}
    {W : Ultrafilter (ℕ × ℕ)} {U : Ultrafilter ℕ}

def R₀ (t : ℕ → ℝ) (i : ℕ) : ℝ := R t (i, 0, 0)

theorem R_row (t : ℕ → ℝ) (p : Index) : R t p = R₀ t p.1 := rfl

def wholeSample (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ)
    (W : Ultrafilter (ℕ × ℕ)) (X Y : operators Light.Wave.Layer)
    (ξ η : sections (family ν)) (s i : ℕ) (j : ℤ) : ℂ :=
  displacedSample (step hν) ((Light.Edge.genuine ν W X).val i) ((Light.Edge.genuine ν W Y).val i)
    (ξ.val i) (η.val i) (s * (⌊Real.exp (t i) / 2⌋₊ + 1)) j

variable (hν : IsFreeBoundaryState betaChi ν)
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {X Y : operators Light.Wave.Layer} {i : ℕ} {B : Finset UniqueCFT.Entropy.Sweep.Site}

include hW in
theorem sample_forward_limit (hX : rowOn W X i B) (ξ η : sections (family ν))
    (s : ℕ) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun q : ℕ × ℕ => latticeSample hν t X Y (push ν ξ) (push ν η) s (i, q) (j : ℤ))
      W (𝓝 (wholeSample hν t W X Y ξ η s i (j : ℤ))) := by
  let L : ℕ := s * (⌊Real.exp (t i) / 2⌋₊ + 1)
  simpa only [latticeSample, wholeSample, speed, displacedSample, Int.natCast_nonneg,
    ite_true, Int.natAbs_natCast, push_apply, Light.Edge.genuine_apply, L] using
    Light.Edge.Heat.forward_limit hν hW hX Y (ξ.val i) (η.val i) (L - j) L j hj

include hW in
theorem sample_reverse_limit (hX : rowOn W X i B) (ξ η : sections (family ν))
    (s : ℕ) {j : ℕ} (hj : 0 < j) :
    Tendsto (fun q : ℕ × ℕ => latticeSample hν t X Y (push ν ξ) (push ν η) s (i, q) (-(j : ℤ)))
      W (𝓝 (wholeSample hν t W X Y ξ η s i (-(j : ℤ)))) := by
  let L : ℕ := s * (⌊Real.exp (t i) / 2⌋₊ + 1)
  have hneg : ¬ 0 ≤ -(j : ℤ) := by omega
  simpa only [latticeSample, wholeSample, speed, displacedSample, ite_eq_right hneg,
    Int.natAbs_neg, Int.natAbs_natCast, push_apply, Light.Edge.genuine_apply, L] using
    Light.Edge.Heat.reverse_limit hν hW hX Y (ξ.val i) (η.val i) L (L - j) j hj

include hW in
theorem sample_close (hX : ∀ᶠ i in U, ∃ B, rowOn W X i B)
    (ξ η : sections (family ν)) (s : ℕ) (a δ : ℝ) :
    ∀ᶠ p in nested U W, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ a * R t p →
      ‖latticeSample hν t X Y (push ν ξ) (push ν η) s p (j : ℤ) -
        wholeSample hν t W X Y ξ η s p.1 (j : ℤ)‖ ≤ Real.exp (-δ * R t p) ∧
      ‖latticeSample hν t X Y (push ν ξ) (push ν η) s p (-(j : ℤ)) -
        wholeSample hν t W X Y ξ η s p.1 (-(j : ℤ))‖ ≤ Real.exp (-δ * R t p) := by
  apply eventually_nested.mpr
  filter_upwards [hX] with i hi
  obtain ⟨B, hB⟩ := hi
  let N : ℕ := ⌈a * R₀ t i⌉₊
  let ε : ℝ := Real.exp (-δ * R₀ t i)
  have hε : 0 < ε := Real.exp_pos _
  have hl (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ∀ᶠ q : ℕ × ℕ in W,
        ‖latticeSample hν t X Y (push ν ξ) (push ν η) s (i, q) (j : ℤ) -
          wholeSample hν t W X Y ξ η s i (j : ℤ)‖ ≤ ε ∧
        ‖latticeSample hν t X Y (push ν ξ) (push ν η) s (i, q) (-(j : ℤ)) -
          wholeSample hν t W X Y ξ η s i (-(j : ℤ))‖ ≤ ε := by
    have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
    filter_upwards
      [Metric.tendsto_nhds.mp (sample_forward_limit (t := t) (Y := Y) hν hW hB ξ η s hj') ε hε,
       Metric.tendsto_nhds.mp (sample_reverse_limit (t := t) (Y := Y) hν hW hB ξ η s hj') ε hε]
      with q hf hr
    exact ⟨(by simpa only [dist_eq_norm] using hf.le),
      (by simpa only [dist_eq_norm] using hr.le)⟩
  filter_upwards [(eventually_all_finset (Finset.Icc 1 N)).mpr hl] with q hq j hj hjr
  rw [R_row] at hjr ⊢
  have hjN : j ≤ N := Nat.cast_le.mp (hjr.trans (Nat.le_ceil _))
  exact hq j (Finset.mem_Icc.mpr ⟨hj, hjN⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
