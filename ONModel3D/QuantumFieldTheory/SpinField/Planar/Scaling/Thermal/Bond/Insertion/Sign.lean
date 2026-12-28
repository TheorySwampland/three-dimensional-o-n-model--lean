module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Insertion.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Dimension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Support
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ReadingRadius

/-! One nonzero overlap with an exterior magnetic dipole suffices to
orient all scales. The first sign follows from Ginibre, and the rest
from positivity for nested true projections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open NonGaussian.Pairing (integrableWords_of_limit)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {Q : FieldLaw 2} {u : ℕ → ℕ}
    {hS : IsRawField S} {f : RealTest} {hup : ∀ i, 0 < u i}
    {L : Line Q} {n : ℕ} {H : Infrared.Dipole}

theorem near_pair_nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (hn : 0 < n) (hH : H.Admissible) (ho : H.Outside) :
    0 ≤ ⟪near ν 1 n, pair ν hS f H (reciprocal n hn)⟫_ℝ := by
  let δ := reciprocal n hn
  let z := probeUnit ν S f
  have hx (σ : SpinConfiguration 2) (η : Pattern 2 (ball (width 1 n))) :
      Infrared.sample hS z δ H (fillRegion _ σ η) = Infrared.sample hS z δ H σ := by
    apply Infrared.sample_congr
    intro x hx
    have hmem : x ∈ ball (width 1 n) := by
      by_contra hh
      exact hx (dite_eq_right hh)
    have hle : ‖x‖ ≤ ‖NonGaussian.Height.point x‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      rw [Int.norm_eq_abs]
      exact NonGaussian.Height.Wave.abs_coord_le (NonGaussian.Height.point x) i
    have hl := mem_ball.mp hmem
    unfold width at hl
    apply ho
    rw [norm_sample_site, show δ.val = (n : ℝ)⁻¹ from rfl,
      inv_mul_le_iff₀ (Nat.cast_pos.mpr hn), mul_one]
    linarith only [hle, hl, Nat.cast_nonneg (α := ℝ) n]
  rw [near, direction, real_inner_smul_left, real_inner_comm, P, pair, ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial, wall_origin]
  apply mul_nonneg (inv_nonneg.mpr (D_pos hν _).le)
  rw [← exterior_pair hν _ _ _ hx]
  exact bond_dipole_nonneg hν hS z δ 0 hH

/-- Only one continuum pairing needs a prescribed sign. -/
def Line.Anchor (L : Line Q) (hQ : Collision.HasProducts Q) : Prop :=
  ∃ H : Infrared.Dipole, H.Admissible ∧ H.Outside ∧
    0 < ⟪L.sphere 1, dipole H hQ⟫_ℝ

private theorem remove_sign {s : ℕ → ℝ} {x y : ℕ → Vector ν} {v w : Magnetic Q}
    (hs : ∀ i, |s i| = 1) (hx : Strong hS f hup (fun i => s i • x i) v)
    (hy : Strong hS f hup y w)
    (hc : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i)))
      atTop (𝓝 Q)) (hn : ∀ i, 0 ≤ ⟪x i, y i⟫_ℝ) (hp : 0 < ⟪v,w⟫_ℝ) :
    Strong hS f hup x v := by
  intro ε hε
  obtain ⟨F,hF,hF'⟩ := hx ε hε
  refine ⟨F,hF,?_⟩
  filter_upwards [hF',(hx.inner hc hy).eventually_const_lt hp] with i hi hj
  rw [real_inner_smul_left] at hj
  have hh := (abs_of_pos (pos_of_mul_pos_left hj (hn i))).symm.trans (hs i)
  rwa [hh, one_smul] at hi

theorem Realizes.directed (h : Realizes ν hS f hup L)
    (hν : IsFreeBoundaryState betaChi ν)
    (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (ha : L.Anchor (integrableWords_of_limit hc)) : Directed ν hS f hup L := by
  obtain ⟨H,hH,ho,hp⟩ := ha
  obtain ⟨s,hs,hs'⟩ := h 1 zero_lt_one
  have h₁ : Strong hS f hup (fun i => near ν 1 (u i)) (L.sphere 1) :=
    remove_sign hs hs' (strong_pair hS H hc) hc.1
      (fun i => near_pair_nonneg hν hS f (hup i) hH ho) hp
  intro a ha
  obtain ⟨c,hc₁,hc₂⟩ := h a ha
  refine remove_sign hc₁ hc₂ h₁ hc.1 (fun i => ?_) ?_
  · unfold near
    rcases le_total (width a (u i)) (width 1 (u i)) with he | he
    · rw [direction_nested hν he]
      exact div_nonneg (D_pos hν _).le (D_pos hν _).le
    · rw [real_inner_comm, direction_nested hν he]
      exact div_nonneg (D_pos hν _).le (D_pos hν _).le
  · rcases le_total 1 a with he | he
    · rw [real_inner_comm]
      exact L.positive he
    · have ht := L.homogeneous ha zero_lt_one (inv_pos.mpr ha)
      rw [mul_inv_cancel₀ ha.ne', one_mul] at ht
      rw [← ht]
      exact L.positive ((one_le_inv₀ ha).mpr he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
