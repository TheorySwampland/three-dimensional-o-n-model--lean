module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Group.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Trial

/-! Uniform bounds for a reflected group along a sequence of rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group

open Stress Stress.Fixed Stress.Fixed.Shell Stress.Fixed.Shell.Slide
open Stress.Fixed.Shell.Slide.Group
open Filter MeasureTheory NonGaussian Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {β : ℝ}

variable {θ : ℕ → ℝ} {μ : ℕ → ProbabilityMeasure (SpinConfiguration 2)}

variable {K L : Type} [Fintype K] [Fintype L] [Subsingleton L]
    {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem estimate (hν : Row β ν)
    {B : K → Block} {n d : ℕ} {i : Fin 3} {h : ℤ} {b : Bool} (H : Frame n d i h b B L)
    {c C : ℝ} (hC : 0 < C) (hm : Door.Mixed β ν (K ⊕ K) (L ⊕ L) c C n)
    (hd : c * n ≤ (d : ℝ)) {s : ℕ} (hs : 1 ≤ s) (hsc : 32 * (s : ℝ) ≤ c * n)
    {Z : Observable} (hZ : Continuous Z) (hz : DependsOn Z (box s : Set Site))
    {R : ℝ} (hR : prediction β Z s ≤ R) :
    pair ν i h (marked L Z (word β ν B)) (marked L Z (word β ν B)) ≤
      C * R ^ Fintype.card (L ⊕ L) := by
  let D := copies B i h
  have he := hm s hs hsc (fun j => (D j).bonds) (fun j => (D j).sites)
    (poles L i h) (marks L i Z) (fun j => (D j).test)
    (fun j => (D j).endpoints) H.inside H.poles_inside
    (fun _ _ hj x hx y hy => hd.trans (H.apart hj x hx y hy))
    (fun _ _ hj => hd.trans (H.poles_apart hj))
    (fun j k x hx => hd.trans (H.block_poles j k x hx))
    (marks_continuous hZ) (marks_depend hz)
    (fun j => (D j).continuous) (fun j => (D j).depends) (fun j => (D j).bounded)
  rw [pair_mixed hν]
  exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_left
      (marks_bound hZ.measurable hR) hC.le))

variable {n r d : ℕ → ℕ} {Z : ℕ → Observable}

/-- The inputs with central insertions use L = Unit and the remaining
squares use L = Empty. The latter still use the same separation scale. -/
theorem uniform (hν : ∀ j, Row (θ j) (μ j)) (hm : MixedBound)
    (ht : Trial θ μ n r Z)
    (hd : ∃ c : ℝ, 0 < c ∧ ∀ᶠ j in atTop, c * n j ≤ (d j : ℝ))
    {B : ℕ → K → Block} {i : Fin 3} {h : ℕ → ℤ} {b : Bool}
    (H : ∀ᶠ j in atTop, Frame (n j) (d j) i (h j) b (B j) L) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ j in atTop,
      pair (μ j) i (h j) (marked L (Z j) (word (θ j) (μ j) (B j))) (marked L (Z j) (word (θ j)
          (μ j) (B j))) ≤ U := by
  obtain ⟨c,hc,hd⟩ := hd
  obtain ⟨C,hC,hbound⟩ := hm (K ⊕ K) (L ⊕ L) c hc
  obtain ⟨q,hq⟩ := exists_nat_gt (max (2 : ℝ) (32 / c))
  have hq' : 2 ≤ q := by exact_mod_cast (le_max_left _ _).trans hq.le
  have hq₀ : 0 < q := by omega
  have hcq := (div_le_iff₀ hc).mp ((le_max_right _ _).trans hq.le)
  obtain ⟨R,hR⟩ := ht.bounded q hq'
  let U := C * (|R| + 1) ^ Fintype.card (L ⊕ L)
  refine ⟨U,by unfold U; positivity,?_⟩
  filter_upwards [H,hd,small_div ht.large ht.small hq₀,hR]
    with j hgj hdj hsj hrj
  have hs : 32 * ((n j / q : ℕ) : ℝ) ≤ c * n j := by
    have hv : (q : ℝ) * (n j / q : ℕ) ≤ n j := by exact_mod_cast Nat.mul_div_le (n j) q
    linarith only [mul_le_mul_of_nonneg_right hcq (Nat.cast_nonneg (α := ℝ) (n j / q)),
      mul_le_mul_of_nonneg_left hv hc.le]
  exact estimate (hν j) hgj hC (hbound _ _ (hν j) (n j)) hdj (show 1 ≤ n j / q by omega) hs
      (ht.continuous j)
    (dependsOn_box_mono hsj.le (ht.support j))
    (hrj.trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Slide.Group
end
