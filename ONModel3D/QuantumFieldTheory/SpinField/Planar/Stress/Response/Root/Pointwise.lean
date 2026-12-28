module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Probe.Bound

/-! A uniform error for each fixed pair of external probes implies the
corresponding two-window Ward estimate. The probes are normalized by
h⁴, so undoing their scales costs exactly eight powers of h. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling


variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {u : Test} {R : Local.Region u} {W : Grid.Window} {H : Grid.Marks}
    {k n : ℕ} {A h B : ℝ}

/-- Test on the support of each original window before integrating
the two probe positions. -/
def PairBound (R : Local.Region u) (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (A h : ℝ) (n : ℕ) (B : ℝ) : Prop :=
  ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right,
    |(h ^ 4) ^ 2 * Probe.variation ν z (mesh n) u h x y -
      (h ^ 4) ^ 2 * paired R ν z W H k A h n x y| ≤ B

theorem PairBound.average (hb : PairBound R ν z W H k A h n B) (s : Scale n A h)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hk : 4 ≤ (k:ℝ)) :
    |Smoothing.translation ν z (mesh n) u h - total R ν z W H k A h n| ≤
      Probe.mass u.left * (Probe.mass u.right * ((h ^ 8)⁻¹ * B)) := by
  have hi := (s.aggregate_memLp hν R W H hk).integrable (by norm_num)
  have hc : Continuous (paired R ν z W H k A h n).uncurry :=
    Probe.continuous_pair (Probe.continuous_signal _ _ _) (Probe.continuous_signal _ _ _) hi
  rw [← Probe.average_variation ν z (mesh n) u s.spacing, ← s.average_paired hν hS R z W H hk]
  refine Probe.average_error u.compact_left u.compact_right
    (Probe.continuous_variation _ _ _ _ _) hc fun x hx y hy => ?_
  have he := hb x hx y hy
  rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _), ← pow_mul] at he
  exact (le_inv_mul_iff₀ (pow_pos s.spacing 8)).mpr he

def probePrice (u : Test) (C : ℝ) : ℝ :=
  (1 + Probe.mass u.left) * (1 + Probe.mass u.right) * C

theorem probePrice_pos {C : ℝ} (hC : 0 < C) (u : Test) : 0 < probePrice u C := by
  have hx := Probe.mass_nonneg u.left
  have hy := Probe.mass_nonneg u.right
  unfold probePrice
  positivity

theorem PairBound.estimate {C c q : ℝ}
    (hb : PairBound R ν z W H k A h n (C * (h ^ (-q) * Real.exp (-(c * depth A h)))))
    (s : Scale n A h) (hC : 0 < C)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hk : 4 ≤ (k:ℝ)) :
    |Smoothing.translation ν z (mesh n) u h - total R ν z W H k A h n| ≤
      probePrice u C * (h ^ (-(8 + q)) * Real.exp (-(c * depth A h))) := by
  refine (hb.average s hν hS hk).trans ?_
  have hx := Probe.mass_nonneg u.left
  have hy := Probe.mass_nonneg u.right
  have hp := s.spacing
  rw [neg_add, Real.rpow_add hp, Real.rpow_neg hp.le 8,
    show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  unfold probePrice
  calc
    _ = Probe.mass u.left * Probe.mass u.right * C *
        ((h ^ 8)⁻¹ * h ^ (-q) * Real.exp (-(c * depth A h))) := by ring
    _ ≤ _ := by
      gcongr <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
