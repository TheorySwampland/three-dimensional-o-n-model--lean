module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Regime

/-! The final reduction of the two-window normalization to estimates
for finite physical plans. The measure is always the marked net law
with the actual Gaussian channels and the two external probes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Scaling
open Mesh.Root (Nets)


variable {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing} {μ : FieldLaw 2}
    {W : Grid.Window} {k : ℕ} {D A : ℝ} {l : Filter (ℝ × ℕ)}

def Estimate (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window)
    (k : ℕ) (D A : ℝ) (l : Filter (ℝ × ℕ)) : Prop :=
  ∀ (u : Test) (a B : ℝ), 0 < a → 1 ≤ B →
    ∃ (R : Local.Region u) (d c C q : ℝ), 0 < d ∧ (∀ p ∈ R.carrier, ‖p‖ ≤ d) ∧
      0 < c ∧ 0 < C ∧ ∀ᶠ t in l, ∃ N : Nets,
        N.k = k ∧ N.D = D ∧ N.length false = t.2 * t.1 ∧
        ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right,
          PriceBound N false R ν z W A t.1 t.2 x y ((d+4)/t.1) (t.1^4) a B
            (C * (t.1 ^ (-q) * Real.exp (-(c * depth A t.1))))

theorem Estimate.pairTail (he : Estimate ν z W k D A l)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atBot (law ν S z) μ) (hr : Regime l) (hA : 0 ≤ A) :
    PairTail ν z W (Grid.heights k D) k A l := by
  intro u
  obtain ⟨a, B, ha, hB, hb⟩ := Probe.marked_bounds hν hS hl W k u
  obtain ⟨R, d, c, C, q, hd, hR, hc, hC, hp⟩ := he u a B ha hB
  refine ⟨R, c, C, q, hc, hC, ?_⟩
  filter_upwards [hr.ready hA R, hr.physical.eventually Coarse.small,
    hr.lattice.eventually hb, hp] with t s hh hn ht
  obtain ⟨N, hk, hD, hℓ, hprice⟩ := ht
  have hu := s.pairBound hν hℓ ha hB hd hR
    (fun x hx y hy w => hn t.1 s.spacing hh x hx y hy N hk false w _) hprice
  simpa only [hk, hD] using hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
