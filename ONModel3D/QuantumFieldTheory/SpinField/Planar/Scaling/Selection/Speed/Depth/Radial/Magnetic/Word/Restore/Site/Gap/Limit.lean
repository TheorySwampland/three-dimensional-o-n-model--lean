module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Gap.Finite

/-! A dominated convergence argument against fixed annular tests retains the
same reflected estimate under almost-everywhere approximation of the reader. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)

variable {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {U W : Reader (A × Tag.Bits)} {ψ : RealTest} {i : Fin 2}
    {p c a b lo hi : ℝ} {ρ : Group3 →* Equiv.Perm A}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

variable {V : ℕ → Reader (A × Tag.Bits)} {u : ℕ → ℝ} {B : ℝ}

theorem test_limit (hc : Stress.ConformalLaw μ δ)
    (hv : Approaches μ V W) (hu : Tendsto u atTop (𝓝 c))
    (hb : ∀ n, |u n| ≤ b) (hψ : MemLp (spin ψ i) 2 μ.toMeasure)
    (hg : MemLp g 2 μ.toMeasure) (x : Point 2) (r : Spacing) :
    Tendsto (fun n => ∫ ω, (Spherical.Cell.error ψ (V n) (u n) i ∘ affine δ x r) ω * g ω ∂μ.toMeasure)
      atTop (𝓝 (∫ ω, (Spherical.Cell.error ψ W c i ∘ affine δ x r) ω * g ω ∂μ.toMeasure)) := by
  let D := major ψ i b
  have hp := preserving hc x r
  have hD : MemLp (D ∘ affine δ x r) 2 μ.toMeasure :=
    (major_mem hψ b).comp_measurePreserving hp
  refine tendsto_integral_of_dominated_convergence (fun ω => D (affine δ x r ω) * ‖g ω‖)
    (fun n => (((error_measurable ..).comp hp.measurable).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)) (hD.integrable_mul hg.norm) ?_ ?_
  · intro n
    refine .of_forall fun ω => ?_
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (error_le (V n) ψ i (hb n) _) (norm_nonneg _)
  filter_upwards [hp.quasiMeasurePreserving.ae (error_limit hv hu ψ i)] with ω hω
  exact hω.mul_const (g ω)

theorem gap_limit (hc : Stress.ConformalLaw μ δ)
    (hv : Approaches μ V W) (hu : Tendsto u atTop (𝓝 c))
    (hb : ∀ n, |u n| ≤ b) (hψ : ∀ i, MemLp (spin ψ i) 2 μ.toMeasure)
    (h : ∀ n, Gap μ (V n) δ ψ (u n) p B) : Gap μ W δ ψ c p B := by
  intro x y r i R hr hy g hm hg
  exact le_of_tendsto (test_limit hc hv hu hb (hψ i) hg x r).abs
    (.of_forall fun n => h n x y r i R hr hy g hm hg)

include s hg in
theorem actual_gap (ho : SignedLaw μ) (hC : fourth μ ψ ≤ C)
    (hψ : (Sphere.magnetic ψ).localCell) (hl : 0 < lo)
    {d : ℝ} (hd : d < 1/2) (hw : Inside W d)
    (he : Letter.Packet.Field.Symmetry.Almost (bits ρ) μ W)
    (hn : Near μ U a W)
    (h : ∀ V, FiniteReadout (bits ρ) V → Near μ U a V → Height μ δ ψ V p lo hi) :
    ∃ c ∈ Set.Icc lo hi, Gap μ W δ ψ c p (1 + hi*(1+C)) := by
  obtain ⟨Y,hY,hy⟩ := Letter.Packet.Field.signed_approximates s.covariance ho hd (bits ρ)
    W hw (Letter.Packet.Field.at_origin he)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.eventually hy)
  choose u hu hgap using fun n : ℕ => finite_gap s hg ho hC hψ hl
    (h (Y (n+N)) (hY _) (hN _ (Nat.le_add_left _ _)))
  obtain ⟨z,hz,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hu
  let V := fun n => Y (φ n + N)
  have hv : Approaches μ V W := by
    filter_upwards [hy] with ω hω
    exact fun a => (hω a).comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  refine ⟨z,hz,gap_limit s.covariance hv ht (b := hi) ?_ (fun i => mem (spin_square s ψ i))
    (fun n => hgap (φ n))⟩
  intro n
  rw [Function.comp_apply,abs_of_pos (hl.trans_le (hu _).1)]
  exact (hu _).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
