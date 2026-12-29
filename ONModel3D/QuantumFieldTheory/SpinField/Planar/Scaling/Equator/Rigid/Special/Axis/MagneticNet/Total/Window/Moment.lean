module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window.Definition

/-! Vacuum moments for clipped insertions with independent time windows. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Margin
open Critical.Vacuum (moment moment_make make)
open Critical.Rotation (Plane)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {Q : FieldLaw 2} {M : MomentFamily 2}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

variable {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (T : Traces hM.1)

local notation "C" => clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

theorem window_word_limit {k : ℕ} (b : Fin k → Slice) (c : ℕ → Fin k → ℝ)
    (hc : ∀ n i, 0 < c n i) (h₁ : ∀ n i, 1 ≤ c n i)
    (htop : ∀ i, Tendsto (fun n => c n i) atTop atTop) :
    Tendsto (fun n => ⟪vacuum Q,(List.ofFn (fun i => T.pulseWindow H (b i) (hc n i))).prod
      (vacuum Q)⟫_ℂ) atTop (𝓝 (moment W (List.ofFn fun i => (b i).entry))) := by
  obtain ⟨A,hA⟩ := T.controlled r hν hS ha hl hn hu hv ht he hp hQ hq h₂ hy hd (fun i => (b i).b) c hc h₁
  have ho := ordered r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd T (fun i => (b i).b) c hc htop
  obtain ⟨hs,hsc,hsm⟩ := Transfer.separated_plane_test
    (fun i => (b i).b.spatial_smooth) (fun i => (b i).b.spatial_compact)
    (fun i => (b i).b.spatial_mass)
  obtain ⟨ht',htc⟩ := Transfer.separated_time_test (fun i => (b i).smooth)
    (fun i => (b i).compact)
  obtain ⟨hg,hgc,heq⟩ := Transfer.separated_smear_data (fun i => (b i).smooth)
    (fun i => (b i).b.spatial_smooth) (fun i => (b i).compact)
    (fun i => (b i).b.spatial_compact)
  let f (i) := JointField.complexify (b i).test
  have hw (X : Config 2 k) : SchwartzMap.productTensor f X = ((∏ i, (b i).test (X i) : ℝ) : ℂ) := by
    rw [SchwartzMap.productTensor_apply,Complex.ofReal_prod]
    rfl
  have hlim := ho.distribution H hA hs.continuous hsc hsm ht'.continuous htc hg hgc heq hM hw
  change Tendsto _ _ (𝓝 (moment W (make (fun i => (b i).b.color) f)))
  rw [moment_make]
  refine hlim.congr fun n => ?_
  exact Transfer.realValue_average H (fun i => T.op (b i).b (hc n i))
    (fun i => (b i).smooth.continuous) (fun i => (b i).compact)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe.Traces
end
