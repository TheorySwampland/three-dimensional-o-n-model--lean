module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Separation.Limit

/-! The one-sided budget on the full free lattice at the measured
temperature. First fix an arbitrary finite set of retained bonds. Its
endpoints stay inside the free volumes throughout the exhaustion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice

open Filter MeasureTheory Set StatisticalMechanics StatisticalMechanics.PhaseDiagram XY
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge relabel relabel_evaluation)
open NonGaussian.Bridge.Separation (bond region contained projection proj_mem tendsto_full)
open scoped Topology

variable (B : Finset LatticeBond) (p : Charge Site) (β d : ℝ)

/-- The graph supplies only its incidence relation. All couplings in
the measurement are the actual parameter `β - u*d`. -/
private abbrev graph (n : ℕ) := NonGaussian.Bridge.Separation.volume betaChi B n

private def inclusion (n : ℕ) : ↥B ↪ ↥(Current.internalBonds (region B n)) :=
  ⟨fun e => ⟨e.val, contained B n e.property⟩, fun _ _ he =>
    Subtype.ext (congrArg (fun e : ↥(Current.internalBonds (region B n)) => e.val) he)⟩

private theorem edge (n : ℕ) (e : ↥B) :
    relabel (projection B n) (bond B e) = (graph B n).charge (inclusion B n e) := by
  obtain ⟨hx, hy⟩ := Current.mem_internal.mp (contained B n e.property)
  have h₁ : projection B n e.val.1 = (graph B n).left (inclusion B n e) :=
    Subtype.ext (proj_mem B n hx)
  have h₂ : projection B n (target e.val) = (graph B n).right (inclusion B n e) :=
    Subtype.ext (proj_mem B n hy)
  rw [bond, map_div, relabel_evaluation, relabel_evaluation, h₁, h₂]
  rfl

private def row (n : ℕ) (u : ℝ) (r : Charge Site) : ℝ :=
  XY.fourier (graph B n).charge (fun _ => β - u*d) (relabel (projection B n) r)

/-- Response of the retained bonds to a simultaneous decrease of all
couplings at speed `d`. No division by the outer expectation is involved. -/
def block (d : ℝ) (w : Charge Site → ℝ) : ℝ :=
  ∑ e : ↥B, d * mark w p (bond B e)

def response (u : ℝ) : ℝ :=
  block B p d (readCharge (freeState (β - u*d)))

private theorem retained_eq (n : ℕ) (u : ℝ) :
    block B p d (row B β d n u) =
      ∑ e : ↥B, Graph.term (graph B n).charge (fun _ => β) (fun _ => d)
        (relabel (projection B n) p) u (inclusion B n e) := by
  simp only [block, row, mark, Graph.term, map_mul, map_div, edge]
  rfl

private theorem continuous_block (n : ℕ) : Continuous (fun u => block B p d (row B β d n u)) := by
  simp only [retained_eq]
  exact continuous_finsetSum _ fun e _ => Graph.continuous_term _ _ _ _ _

private theorem tendsto_block {u : ℝ} (hu : 0 ≤ β - u*d) :
    Tendsto (fun n => block B p d (row B β d n u)) atTop (𝓝 (response B p β d u)) := by
  have ht (r : Charge Site) : Tendsto (fun n => row B β d n u r) atTop
      (𝓝 (readCharge (freeState (β-u*d)) r)) :=
    tendsto_full (β := betaChi) B hu r
  exact tendsto_finsetSum _ fun e _ => (((((ht _).add (ht _)).div_const _).sub
    ((ht p).mul (ht (bond B e)))).const_mul d)

private theorem norm_block (n : ℕ) {u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ β - u*d) :
    ‖block B p d (row B β d n u)‖ ≤ ∑ _e : ↥B, d := by
  have hn (r : Charge Site) : 0 ≤ row B β d n u r := fourier_nonneg _ (fun _ => hu) _
  have ha (r : Charge Site) : row B β d n u r ≤ 1 := Current.fourier_le_one _ _ _
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  have h₀ : 0 ≤ d * mark (row B β d n u) p (bond B e) := by
    have ht := Graph.term_nonneg (graph B n).charge (fun _ => β) (fun _ => d)
      (relabel (projection B n) p) (t := u) (fun _ => hd) (fun _ => hu) (inclusion B n e)
    simpa only [Graph.term, mark, row, map_mul, map_div, edge, decrease] using! ht
  rw [Real.norm_of_nonneg h₀]
  apply mul_le_of_le_one_right hd
  rw [mark]
  exact (sub_le_self _ (mul_nonneg (hn _) (hn _))).trans (by
    linarith only [ha (p * bond B e), ha (p / bond B e)])

variable {β d : ℝ}

theorem nonneg (hd : 0 ≤ d) {u : ℝ} (hu : 0 ≤ β - u*d) : 0 ≤ response B p β d u := by
  refine Finset.sum_nonneg fun e _ => mul_nonneg hd ?_
  have ht := NonGaussian.Bridge.Arm.freeState_ginibre hu
    (NonGaussian.Dipole.local_charge p) (NonGaussian.Dipole.local_charge (bond B e))
  rw [mark]
  linarith only [ht]

/-- The finite-volume functions are continuous and have one common
bound on each range of nonnegative inverse temperatures. -/
theorem integrable {h : ℝ} (hd : 0 ≤ d) (ha : h*d ≤ β) :
    IntegrableOn (response B p β d) (Ioc (0 : ℝ) h) := by
  have hγ (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) h) : 0 ≤ β - u*d :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hu.2 hd).trans ha)
  have hi : IntegrableOn (fun _ => ∑ _e : ↥B, d) (Ioc (0 : ℝ) h) :=
    integrableOn_const measure_Ioc_lt_top.ne
  apply Integrable.mono' hi
  · apply aestronglyMeasurable_of_tendsto_ae atTop fun n =>
      (continuous_block B p β d n).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact tendsto_block B p β d (hγ u hu)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact le_of_tendsto (tendsto_block B p β d (hγ u hu)).norm
      (Eventually.of_forall fun n => norm_block B p β d n hd (hγ u hu))

/-- The full free state is taken separately at each intermediate
temperature. Boundedness for a fixed retained set justifies this limit. -/
theorem retained {h : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (ha : h*d ≤ β) :
    (∫ u in (0 : ℝ)..h, response B p β d u) ≤
      readCharge (freeState β) p - readCharge (freeState (β - h*d)) p := by
  have hβ := (mul_nonneg hh hd).trans ha
  have hγ (u : ℝ) (hu : u ∈ Ioc (0 : ℝ) h) : 0 ≤ β - u*d :=
    sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hu.2 hd).trans ha)
  have ht : Tendsto (fun n => ∫ u in (0 : ℝ)..h, block B p d (row B β d n u))
      atTop (𝓝 (∫ u in (0 : ℝ)..h, response B p β d u)) := by
    simp only [intervalIntegral.integral_of_le hh]
    refine tendsto_integral_of_dominated_convergence (fun _ => ∑ _e : ↥B, d)
      (fun n => (continuous_block B p β d n).aestronglyMeasurable)
      (integrableOn_const measure_Ioc_lt_top.ne) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact norm_block B p β d n hd (hγ u hu)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact tendsto_block B p β d (hγ u hu)
  refine le_of_tendsto_of_tendsto ht ((tendsto_full (β := betaChi) B hβ p).sub
    (tendsto_full (β := betaChi) B (sub_nonneg.mpr ha) p)) ?_
  refine Eventually.of_forall fun n => ?_
  simp only [retained_eq]
  exact Graph.retained (graph B n).charge (fun _ => β) (fun _ => d)
    (relabel (projection B n) p) (inclusion B n) hh (fun _ => hd) (fun _ => ha)

/-- Retaining no bonds gives monotonicity of every real local word. -/
theorem monotone {h : ℝ} (hh : 0 ≤ h) (hd : 0 ≤ d) (ha : h*d ≤ β) :
    readCharge (freeState (β - h*d)) p ≤ readCharge (freeState β) p := by
  have hl := retained ∅ p hh hd ha
  simpa [response, block, sub_nonneg] using hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice
