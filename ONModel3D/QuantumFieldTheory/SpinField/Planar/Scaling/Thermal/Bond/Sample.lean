module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! Bounded continuous observations of the actual probe-normalized
magnetic field. A test in the annulus between radii a/4 and a/2
misses both small balls of the transverse pair at separation a. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian.Height (point)
open QFTInfra.Foundation (Point)
open scoped InnerProductSpace Topology BoundedContinuousFunction

abbrev Test := Field 2 →ᵇ ℝ
abbrev Magnetic (Q : FieldLaw 2) := Lp ℝ 2 Q.toMeasure

/-- The test only observes field evaluations supported in this annulus. -/
def Annular (a : ℝ) (F : Test) : Prop :=
  ∀ ω ω' : Field 2, (∀ g : SpinTest 2,
    (∀ x, radius x ∉ Set.Ioo (a/4) (a/2) → g x = 0) → ω g = ω' g) → F ω = F ω'

def probe (Q : FieldLaw 2) (F : Test) : Magnetic Q :=
  BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ F

variable (ν : State) {S : LatticeFamily} (hS : IsRawField S) (f : RealTest)

def sample (δ : Spacing) (F : Test) : C(SpinConfiguration 2,ℝ) :=
  ⟨_, F.continuous.comp ((lattice_scaled hS (probeUnit ν S f)).continuous δ)⟩

def read (δ : Spacing) (F : Test) : Vector ν :=
  ContinuousMap.toLp 2 ν.toMeasure ℝ (sample ν hS f δ F)

theorem read_sq (δ : Spacing) (F : Test) :
    ‖read ν hS f δ F‖ ^ 2 = ∫ ω, (F * F) ω ∂(law ν S (probeUnit ν S f) δ).toMeasure := by
  rw [← real_inner_self_eq_norm_sq, read, ContinuousMap.inner_toLp, law,
    ProbabilityMeasure.toMeasure_map, integral_map
      ((lattice_scaled hS (probeUnit ν S f)) δ).1.aemeasurable
      (F*F).continuous.aestronglyMeasurable]
  simp only [starRingEnd_apply, star_trivial]
  rfl

theorem probe_sq (Q : FieldLaw 2) (F : Test) :
    ‖probe Q F‖ ^ 2 = ∫ ω, (F * F) ω ∂Q.toMeasure := by
  rw [← real_inner_self_eq_norm_sq, probe, BoundedContinuousFunction.inner_toLp]
  simp only [starRingEnd_apply, star_trivial]
  rfl

theorem tendsto_read_sq {δ : ℕ → Spacing} {Q : FieldLaw 2}
    (h : Tendsto (fun i => law ν S (probeUnit ν S f) (δ i)) atTop (𝓝 Q)) (F : Test) :
    Tendsto (fun i => ‖read ν hS f (δ i) F‖ ^ 2) atTop (𝓝 (‖probe Q F‖ ^ 2)) := by
  simp only [read_sq, probe_sq]
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h (F * F)

theorem radius_sample {n : ℕ} (hn : 0 < n) (x : Site) :
    radius (fun i => (reciprocal n hn).val * (x i : ℝ)) = ‖point x‖ / (n : ℝ) := by
  change radius ((n : ℝ)⁻¹ • (fun i => (x i : ℝ) : Point 2)) = _
  rw [Collision.radius_eq_length, NonGaussian.Harmonic.Magnetic.length,
    WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_eq_div]
  rfl

variable {a b : ℝ} {n : ℕ} {F : Test}

theorem sample_fill (hn : 0 < n) (hF : Annular a F) {A : Finset Site}
    (hA : ∀ x ∈ A, ‖point x‖ / (n : ℝ) ∉ Set.Ioo (a/4) (a/2))
    (σ : SpinConfiguration 2) (η : Pattern 2 A) :
    sample ν hS f (reciprocal n hn) F (fillRegion A σ η) =
      sample ν hS f (reciprocal n hn) F σ := by
  apply hF
  intro g hg
  have hs := ((lattice_scaled hS (probeUnit ν S f)) (reciprocal n hn)).2
  refine ((hs (fillRegion A σ η) g).congr_fun ?_).unique (hs σ g)
  intro x
  by_cases hx : x ∈ A
  · rw [hg _ (by rw [radius_sample]; exact hA x hx), inner_zero_left, inner_zero_left]
  · simp only [fillRegion, dite_eq_right hx]

theorem sample_near (hn : 0 < n) (hF : Annular b F) (hab : a ≤ b)
    (σ : SpinConfiguration 2) (η : Pattern 2 (ball (a * n / 4))) :
    sample ν hS f (reciprocal n hn) F (fillRegion (ball (a * n / 4)) σ η) =
      sample ν hS f (reciprocal n hn) F σ := by
  refine sample_fill ν hS f hn hF (fun x hx hx' => ?_) σ η
  have h := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp hx'.1
  linarith only [h, mem_ball.mp hx, mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n)]

theorem sample_far (hn : 0 < n) (hF : Annular a F) (ha : 4 < a * n)
    (σ : SpinConfiguration 2)
    (η : Pattern 2 (move (endSite ⌊a * n⌋₊) (ball (a * n / 4)))) :
    sample ν hS f (reciprocal n hn) F
        (fillRegion (move (endSite ⌊a * n⌋₊) (ball (a * n / 4))) σ η) =
      sample ν hS f (reciprocal n hn) F σ := by
  refine sample_fill ν hS f hn hF ?_ σ η
  intro x hx hx'
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
  have hi := (div_lt_iff₀ (Nat.cast_pos.mpr hn)).mp hx'.2
  let y := endSite ⌊a * n⌋₊ + w
  have hu : (y 1 : ℝ) < a / 2 * n :=
    ((le_abs_self _).trans (NonGaussian.Height.Wave.abs_coord_le (point y) 1)).trans_lt hi
  have hw' : -(a * n / 4) < (w 1 : ℝ) :=
    (abs_lt.mp ((NonGaussian.Height.Wave.abs_coord_le (point w) 1).trans_lt (mem_ball.mp hw))).1
  simp only [y, endSite, Pi.add_apply, Pi.single_eq_same, Int.cast_add, Int.cast_natCast] at hu
  linarith only [hu,hw',ha,Nat.lt_floor_add_one (a * n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
