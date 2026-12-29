module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior

open Critical Filter MeasureTheory Scaling Strong
open Footprint (planeLift)
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Scaling.Equator.Loop.Time
open Recovery.Plane.Embedding (physical realVector)
open Hole.Rectangle (hole collar)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped Topology ComplexInnerProductSpace

theorem square_reading {μ : FieldLaw 2} {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) :
    ∃ x₂ : Lp ℝ 2 μ.toMeasure, x₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure ∧
      ⇑x₂ =ᵐ[μ.toMeasure] fun ω => (x ω)^2 := by
  obtain ⟨f,hf,he⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
  let g (ω : Field 2) := (f ω)^2
  have hg : Measurable[zeroRecord] g := by
    let _ : MeasurableSpace (Field 2) := zeroRecord
    exact hf.measurable.pow_const 2
  have hm : MemLp g 2 μ.toMeasure := by
    refine MemLp.of_bound (hg.mono zeroRecord_le le_rfl).aestronglyMeasurable 1 ?_
    filter_upwards [hb,he] with ω hω hfe
    change x ω = f ω at hfe
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f ω)),← hfe]
    calc
      (x ω)^2 = |x ω|^2 := (sq_abs _).symm
      _ ≤ (1 : ℝ)^2 := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr hω
      _ = 1 := one_pow _
  refine ⟨hm.toLp g,mem_lpMeas_iff_aestronglyMeasurable.mpr
    ⟨g,hg.stronglyMeasurable,hm.coeFn_toLp⟩,?_⟩
  exact hm.coeFn_toLp.trans (he.symm.pow_const 2)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {F : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (R : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field F z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hF : IsRawField F) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν F z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

/-- The finite joint resampling identity on the physical plane suffices
for strong rectangular recovery, with the square reading supplied
internally by the time-zero germ. -/
theorem expands_of_matrix
    (h : ∀ (u v : ℂ), u.re ≤ v.re → u.im ≤ v.im → ∀ d : ℝ, 0 < d →
      ∀ (x x₂ : Lp ℝ 2 μ.toMeasure),
      ∀ (hx₀ : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
        (hx₂ : x₂ ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure),
      x ∈ lpMeas ℝ ℝ (Separation.Boundary.germ (planeLift '' Local.rectangle u v)) 2 μ.toMeasure →
      (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
      (⇑x₂ =ᵐ[μ.toMeasure] fun ω => (x ω)^2) →
      ∀ (U : Ultrafilter ℕ) (hu : (U : Filter ℕ) ≤ atTop),
        ∃ (V : Ultrafilter Light.Index) (hv : (V : Filter Light.Index) ≤ Light.mesh U),
          ∀ᶠ M : ℝ in atTop, ∀ᶠ w : ℝ in 𝓝[>] 0,
            let b := fun i => (a i).val⁻¹
            let T := Light.Ultra.operator V (Hole.Layer.joint (hole b u v d M w)
              (collar b u v d M w) Finset.univ)
            let j := physical R hν hF ha hl hn hu hv
            ⟪j (realVector x hx₀), T (j (realVector x hx₀))⟫ =
              ⟪j (realVector x₂ hx₂), T (Light.Ultra.vector V Light.Wave.state)⟫) :
    Expands R := by
  intro u v hu hv d hd x hx hb U hU
  have hx₀ := lpMeas_mono μ.toMeasure (Footprint.germ_le_zeroRecord (Local.rectangle u v)) hx
  obtain ⟨x₂,hx₂,hsq⟩ := square_reading hx₀ hb
  obtain ⟨V,hV,hT⟩ := h u v hu hv d hd x x₂ hx₀ hx₂ hx hb hsq U hU
  exact Hole.interior_of_matrix R hν hF ha hl hn hU hV hx₀ hx₂ hb hsq hu hv hx hd hT

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Contact.Interior
end
