module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Slide.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound

/-! # Iterating the two-plane inequality

With one bounded inner norm, an arbitrarily small fraction of the
normalizing amplitude pays for reading the outer mirror, even if
the two physical radii differ by a large fixed factor. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Critical NonGaussian Filter Stress.Fixed Stress.Fixed.Construction
open Selection Selection.Observation.Estimate
open Selection.Observation.Estimate.Discrete (Raw signal signal_nonneg)
open Speed (exponential error)
open Set MeasureTheory
open scoped Topology

variable {V : ℝ → Raw} {t₀ α κ ξ β ν r K A ε : ℝ} {T : Template (signal V)}
  {μ : ProbabilityMeasure (SpinConfiguration 2)} {X : Observable} {m s : ℕ}

open Shell (mirror mirror_nonneg)
open Shell.Slide
open Displacement (coord_le inBox_bounded mirror_antitone)
open QFTInfra.LatticeMaximalCorrelation (Normal)

/-- Cauchy at the two outer planes bounds a reading at their midpoint. -/
theorem midpoint (hμ : IsFreeBoundaryState betaChi μ)
    (hb : IsBoundedObservable X) (hx : DependsOn X (box m : Set Site)) (hs : m ≤ s) :
    mirror μ X s ^ 2 ≤ mirror μ X m * mirror μ X (2*s-m) := by
  have h : Local (lower 2 m) X := by
    refine ⟨hb,box m,(box m).finite_toSet,?_,hx⟩
    exact fun x h => (coord_le h 2).2
  have h' : Local (upper 2 (2*(s:ℤ)-m)) (Shell.Slide.flip 2 s X) := by
    apply h.pull ((Normal.axis 2).mirror (2*s))
    intro x h
    change x 2 ≤ m at h
    change _ ≤ (Normal.axis 2).mirror (2*s) x 2
    rw [Normal.axis_mirror,QFTInfra.LatticeMaximalCorrelation.axisReflection,Function.update_self]
    omega
  let hr := (Threshold.reflected hμ).1
  have hy : Local (upper 2 m) (Shell.Slide.flip 2 s X) :=
    h'.mono (fun _ hu => (by omega : (m:ℤ) ≤ 2*s-m).trans hu)
  have hc := pair_sq_le hr le_rfl h hy
  rw [pair_flip hr hb] at hc
  have hw (n : ℕ) (hmn : m ≤ n) : mirror μ X n ^ 2 = pair μ 2 n X X := by
    have hl := inBox_bounded μ hb hx
    rw [Shell.mirror_sq hμ hl.measurable hl.memLp hx hmn]
    unfold pair raw Shell.Slide.flip
    simp only [Normal.reflect,Normal.axis_mirror]
  apply le_of_sq_le_sq _ (mul_nonneg (mirror_nonneg ..) (mirror_nonneg ..))
  rw [mul_pow,hw m le_rfl,hw (2*s-m) (by omega),hw s hs,
    Nat.cast_sub (by omega : m ≤ 2*s),Nat.cast_mul,Nat.cast_ofNat]
  exact hc

/-- This form works uniformly when the amplitude can itself vanish in
the limit. The number of doublings is fixed independently of the lattice. -/
theorem outer (hμ : IsFreeBoundaryState betaChi μ)
    (hA : 0 < A) (hε : 0 < ε) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ {m n : ℕ} {X : Observable} {a : ℝ}, IsBoundedObservable X →
      DependsOn X (box m : Set Site) → m ≤ n → n ≤ m + 2 ^ j * m → 0 < a →
      mirror μ X m ≤ A * a → mirror μ X (2*m) ≤ ε * a + C * mirror μ X n := by
  induction j generalizing ε with
  | zero =>
    refine ⟨1, one_pos, ?_⟩
    intro m n X a hb hx hm hn ha _
    rw [one_mul]
    exact (mirror_antitone hμ (inBox_bounded μ hb hx) hm (by simp at hn; omega)).trans
      (le_add_of_nonneg_left (mul_nonneg hε.le ha.le))
  | succ j ih =>
    obtain ⟨C,hC,h⟩ := ih (half_pos hε)
    let δ := ε / (2 * C)
    have hd : 0 < δ := by unfold δ; positivity
    refine ⟨C * (A / δ),by positivity,?_⟩
    intro m n X a hb hx hm hn ha hu
    let s := m + 2 ^ j * m
    have hs : m ≤ s := Nat.le_add_right ..
    have hf : n ≤ 2 * s - m := by
      rw [pow_succ,mul_right_comm] at hn
      unfold s
      omega
    have hb' : mirror μ X s ≤ δ * a + A / δ * mirror μ X n := by
      by_cases hl : mirror μ X s ≤ δ * a
      · exact hl.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (mirror_nonneg ..)))
      have hl' := lt_of_not_ge hl
      have hp := (midpoint hμ hb hx hs).trans (mul_le_mul hu
        (mirror_antitone hμ (inBox_bounded μ hb hx) hm hf)
        (mirror_nonneg ..) (by positivity))
      refine le_add_of_nonneg_of_le (by positivity) ?_
      apply le_of_mul_le_mul_left _ (mul_pos hd ha)
      refine (mul_le_mul_of_nonneg_right hl'.le (mirror_nonneg ..)).trans ?_
      rw [← sq]
      exact hp.trans_eq (by field_simp)
    have he : C * δ = ε / 2 := by unfold δ; field_simp
    refine (h hb hx hs le_rfl ha hu).trans ?_
    rw [mul_assoc C]
    linarith only [mul_le_mul_of_nonneg_left hb' hC.le, congrArg (· * a) he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
