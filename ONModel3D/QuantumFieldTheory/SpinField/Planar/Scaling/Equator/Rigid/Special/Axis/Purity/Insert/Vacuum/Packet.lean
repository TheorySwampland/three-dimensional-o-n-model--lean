module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum.Bump
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Product

/-! Compactly supported tests of positive time define future vectors.
Their projected norm is the magnetic moment of a doubled word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Critical Metric
open Equator.Rigid (normalizedKernel)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table
open Planar.Recovery.Plane (futureSpace project space)
open Radial.Element (Admissible)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Planar.Recovery.Plane (mirror_preserving reflected_complex)
open Planar.Recovery.Strong.Magnetic (info)
open FirstZero.Ball (RealWord)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    (g : Grid hν U t)

variable {m : ℕ} (l : Fin m → Fin 2) (f : Fin m → RealTest)

theorem packet_mem :
    MemLp (fun ω : Field 2 => ((∏ i, ω (componentTest (l i) (f i)) : ℝ) : ℂ)) 2 g.Q.toMeasure :=
  Complex.ofRealCLM.comp_memLp' (Planar.Stress.Shear.Net.Law.memLp_product
    (FirstZero.cluster_regular hν g.raw g.probe g.cluster).products
    (fun i => componentTest (l i) (f i)))

/-- The complex magnetic product before time-zero projection. -/
def packet : Lp ℂ 2 g.Q.toMeasure := (packet_mem g l f).toLp _

theorem packet_ae :
    ⇑(packet g l f) =ᵐ[g.Q.toMeasure] fun ω => ((∏ i, ω (componentTest (l i) (f i)) : ℝ) : ℂ) :=
  (packet_mem g l f).coeFn_toLp

theorem packet_future (hf : Admissible f) : packet g l f ∈ futureSpace g.Q := by
  let P (ω : Field 2) : ℝ := ∏ i, ω (componentTest (l i) (f i))
  have hm : Measurable[info Planar.Recovery.Plane.future] P := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have hs : tsupport ⇑(componentTest (N := 2) (l i) (f i)) ⊆ tsupport ⇑(f i) :=
      tsupport_comp_subset (g := fun s : ℝ => s • EuclideanSpace.single (l i) (1 : ℝ)) (zero_smul _ _) (f i)
    exact Planar.Recovery.Strong.Magnetic.evaluate
      ((hf.compact i).of_isClosed_subset (isClosed_tsupport _) hs) (hs.trans (hf.future i))
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable.congr (packet_ae g l f).symm)

theorem project_square (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2)) (hf : Admissible f) :
    ‖project g.Q (packet g l f)‖ ^ 2 = RealWord g.Q (Fin.append l l) (doubled f) := by
  have hθ := mirror_preserving hν g.raw g.limit
  have he : ⇑(Lp.compMeasurePreservingₗᵢ ℂ zeroMirror hθ (packet g l f)) =ᵐ[g.Q.toMeasure]
      (fun ω : Field 2 => ((∏ i, ω (componentTest (l i) (f i)) : ℝ) : ℂ)) ∘ zeroMirror :=
    (Lp.coeFn_compMeasurePreserving _ hθ).trans (hθ.quasiMeasurePreserving.ae_eq_comp (packet_ae g l f))
  have h := packet_future g l f hf
  apply Complex.ofReal_injective
  rw [Complex.ofReal_pow]
  refine (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (project g.Q (packet g l f))).symm.trans ?_
  rw [← reflected_complex hν g.raw g.vanishing g.limit hn h h, L2.inner_def,
    RealWord, mixedMoment, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [he, packet_ae g l f] with ω h₁ h₂
  rw [h₁, h₂, Function.comp_apply, RCLike.inner_apply', Complex.conj_ofReal]
  simp only [doubled, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Function.comp_apply, zeroMirror_component, Complex.ofReal_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Vacuum
end
