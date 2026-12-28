module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Local.Ward

/-! Two orders of limits for the actual net. Only the finite-table
truncation estimate remains in each hypothesis. No moment estimate,
Taylor remainder or representation of a tensor by its contractions is
part of either input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling


variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {k : ℕ} {W : Grid.Window} {H : Grid.Marks} {A : ℝ} {f : ℕ → ℝ}

/-- Accuracy of the finite, truncated three-point chains, with physical
report spacing set by the given sequence. -/
def Tail (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (H : Grid.Marks) (k : ℕ) (A : ℝ) (f : ℕ → ℝ) : Prop :=
  ∀ u : Test, ∃ (R : Local.Region u) (c C q : ℝ), 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
    |Smoothing.translation ν z (mesh n) u (f n) - total R ν z W H k A (f n) n| ≤
      C * (f n ^ (-q) * Real.exp (-(c * depth A (f n))))

/-- First take the lattice spacing to zero, then send h to zero. -/
def CoarseTail (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (H : Grid.Marks) (k : ℕ) (A : ℝ) : Prop :=
  ∀ u : Test, ∃ (R : Local.Region u) (c C q : ℝ), 0 < c ∧ 0 < C ∧
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      |Smoothing.translation ν z (mesh n) u h - total R ν z W H k A h n| ≤
        C * (h ^ (-q) * Real.exp (-(c * depth A h)))

theorem Tail.expansion (he : Tail ν z W H k A f)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : 4 ≤ (k : ℝ)) (hA : 0 ≤ A)
    (hf : Tendsto f atTop (𝓝[>] (0 : ℝ)))
    (ht : Tendsto (fun n : ℕ => (n:ℝ) * f n) atTop atTop) :
    Local.Expansion ν z (Mesh.physical (Grid.Net.reading W ν H k) f A) f A := by
  intro u
  obtain ⟨R, c, C, q, hc, hC, ht'⟩ := he u
  obtain ⟨L, hv⟩ := Flux.regular_stream u
  have hs := eventual_scale hA hf ht
  have hL := hv.pos
  refine ⟨R, fun n => correctionArray ν W H k A u Flux.quadratic (f n) n,
    fun n => correctionArray ν W H k A u Flux.remainder (f n) n, ?_, ?_, c, C, q, hc, hC, ?_⟩
  · refine ⟨102, price W k 1 (24*L), 24, by norm_num, price_pos W hk 1 (by positivity), ?_⟩
    filter_upwards [hs] with n hn x _
    exact hn.quadratic hν W H hk hv x
  · refine ⟨102, price W k 2 (24*L), 24, by norm_num, price_pos W hk 2 (by positivity), ?_⟩
    filter_upwards [hs] with n hn x _
    exact hn.remainder hν W H hk hv x
  · filter_upwards [hs, ht'] with n hn hb
    rw [hn.total_expansion hν hS R z W H hk] at hb
    exact hb

theorem CoarseTail.expansion (he : CoarseTail ν z W H k A)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hk : 4 ≤ (k : ℝ)) (hA : 0 ≤ A) :
    Coarse.Expansion ν z (Grid.Net.reading W ν H k) A := by
  intro u
  obtain ⟨R, c, C, q, hc, hC, ht'⟩ := he u
  obtain ⟨L, hv⟩ := Flux.regular_stream u
  have hs := coarse_scale hA
  have hL := hv.pos
  refine ⟨R, correctionArray ν W H k A u Flux.quadratic,
    correctionArray ν W H k A u Flux.remainder, ?_, ?_, c, C, q, hc, hC, ?_⟩
  · refine ⟨102, price W k 1 (24*L), 24, by norm_num, price_pos W hk 1 (by positivity), ?_⟩
    filter_upwards [hs] with h hh
    filter_upwards [hh] with n hn x _
    exact hn.quadratic hν W H hk hv x
  · refine ⟨102, price W k 2 (24*L), 24, by norm_num, price_pos W hk 2 (by positivity), ?_⟩
    filter_upwards [hs] with h hh
    filter_upwards [hh] with n hn x _
    exact hn.remainder hν W H hk hv x
  · filter_upwards [hs, ht'] with h hh ht''
    filter_upwards [hh, ht''] with n hn hb
    rw [hn.total_expansion hν hS R z W H hk] at hb
    exact hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
