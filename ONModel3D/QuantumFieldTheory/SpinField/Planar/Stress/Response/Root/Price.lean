module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Retained
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.PairTail

/-! Averaging over the physical net. The two inputs are estimates for
total rigid derivatives and for posterior distances. They may vary
with the public design, and a measurable majorant suffices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root

open Critical Filter MeasureTheory QFTInfra.Foundation
open NonGaussian Mesh
open scoped Topology
open Mesh.Root (Nets)
open Chain.Detector (joint)
open Scaling


variable {N : Nets} {b : Bool} {ν : Grid.Law} {z : Spacing → Spacing}
    {n : ℕ} {h A L a B D : ℝ} {u : Test} {R : Local.Region u}
    {W : Grid.Window} {x y : Point 2}

/-- Before integrating in the root offset, orientation, and height field.
The separated vertex is chosen independently for each tuple. -/
def PriceBound (N : Nets) (b : Bool) (R : Local.Region u)
    (ν : Grid.Law) (z : Spacing → Spacing) (W : Grid.Window) (A h : ℝ) (n : ℕ)
    (x y : Point 2) (L c a B D : ℝ) : Prop :=
  ∃ K : Nets.Sample → ℝ, Integrable K Nets.law.toMeasure ∧
    (∫ w, K w ∂Nets.law.toMeasure) ≤ D ∧ ∀ᵐ w ∂Nets.law.toMeasure,
      ∃ (j : Probe.Selection (Grid.Net.Index N.k L ⊕ Fin 2)) (E : ℝ),
        Chain.MeanAbs (joint ν (Grid.Net.Index N.k L ⊕ Fin 2)).toMeasure
          (Probe.rigidTest ν (markedTable N b w W ν z n h L c x y) u
            (Probe.meanProduct ν z (mesh n) h c x y)) E ∧
        designPrice N b w R ν z W A h n x y L c a B j + E ≤ K w

theorem PriceBound.average {c : ℝ} (hp : PriceBound N b R ν z W A h n x y L c a B D)
    (s : Ready R n A h) (hν : IsFreeBoundaryState betaChi ν)
    (hℓ : N.length b = n*h) (ha : 0 < a) (hB : 1 ≤ B)
    (hx : x ∈ tsupport ⇑u.left) (hy : y ∈ tsupport ⇑u.right)
    (hf : ∀ᵐ w ∂Nets.law.toMeasure, Covers N b w R n (depth A h) L)
    (hb : ∀ w, Probe.Bounds ν h a B (markedTable N b w W ν z n h L c x y)) :
    |c ^ 2 * Probe.variation ν z (mesh n) u h x y -
      c ^ 2 * paired R ν z W (Grid.heights N.k N.D) N.k A h n x y| ≤ D := by
  obtain ⟨K, hk, hd, he⟩ := hp
  obtain ⟨hi, hr⟩ := s.toScale.record hν b hℓ R z W x y
  let C := c ^ 2 * Probe.variation ν z (mesh n) u h x y
  let F (w) := C - c ^ 2 * recorded N b R ν z W A h n x y w
  have hm : Integrable F Nets.law.toMeasure := (integrable_const C).sub (hi.const_mul _)
  have heq : (∫ w, F w ∂Nets.law.toMeasure) = C -
      c ^ 2 * paired R ν z W (Grid.heights N.k N.D) N.k A h n x y := by
    unfold F
    rw [integral_sub (integrable_const C) (hi.const_mul _), integral_const,
      probReal_univ, one_smul, integral_const_mul, hr]
  rw [← heq]
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae hm.abs hk ?_).trans hd)
  filter_upwards [hf, he] with w hw hw'
  obtain ⟨j, E, hE, hb'⟩ := hw'
  exact (s.design hν z W hℓ hw c hx hy ha hB (hb w) j hE).trans hb'

theorem Ready.pairBound (s : Ready R n A h)
    (hν : IsFreeBoundaryState betaChi ν) (hℓ : N.length b = n*h)
    (ha : 0 < a) (hB : 1 ≤ B)
    {d : ℝ} (hd : 0 < d) (hR : ∀ p ∈ R.carrier, ‖p‖ ≤ d)
    (hb : ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right,
      ∀ w, Probe.Bounds ν h a B (markedTable N b w W ν z n h ((d+4)/h) (h^4) x y))
    (hp : ∀ x ∈ tsupport ⇑u.left, ∀ y ∈ tsupport ⇑u.right,
      PriceBound N b R ν z W A h n x y ((d+4)/h) (h^4) a B D) :
    PairBound R ν z W (Grid.heights N.k N.D) N.k A h n D := by
  intro x hx y hy
  have hf := (phaseIn_ae b).mono (fun _ hw =>
    covers R hw hℓ s.positive s.spacing s.depth s.width hd hR)
  exact (hp x hx y hy).average s hν hℓ ha hB hx hy hf (hb x hx y hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response.Root
end
