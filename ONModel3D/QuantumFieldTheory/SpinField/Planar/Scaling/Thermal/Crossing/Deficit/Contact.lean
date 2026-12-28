module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Deficit.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Mesh
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Separate.Trace
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Density
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump

/-! When all separated pairs vanish, the variance is supported on the
diagonal. The lattice contact estimate makes this a multiple of the
integrated trace, and the original probe fixes the multiple. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing

open Critical Critical.Interaction Filter MeasureTheory NonGaussian QFTInfra.Foundation
open QFTInfra.OsterwalderSchraderAxiom OSReconstruction
open Critical.Rotation (productTest moment_product)
open Equator.Magnetic (kernel)
open Selection
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}

private theorem pair_zero (hz : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = 0)
    (x : Config 2 2) : kernel Q 2 (fun _ => 0) x = 0 := by
  by_cases hi : Function.Injective x
  · have he : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
    have hl : (![0,0] : Fin 2 → Fin 2) = fun _ => 0 := by funext i; fin_cases i <;> rfl
    have hv := hz _ _ (hi.ne (by decide : (0:Fin 2) ≠ 1))
    erw [hl,he] at hv
    exact hv
  simp only [kernel,ite_eq_right hi]

private theorem trace_zero {M : MomentFamily 2} (hm : Separate.FromMesh M)
    (hk : RepresentsSeparated M (kernel Q))
    (hz : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = 0)
    (g : Test 2 2) (hg : HasCompactSupport ⇑g) (ht : (∫ x, pairTrace g x) = 0) :
    M 2 (fun _ => 0) g = 0 := by
  have he (s : ℕ) : M 2 (fun _ => 0) (pairCut s 0 1 g) = M 2 (fun _ => 0) g := by
    have hd : Disjoint (tsupport ⇑(g - pairCut s 0 1 g)) (coincidenceLocus 2 2) := by
      rw [Set.disjoint_left]
      rintro x hx ⟨i,j,hij,h⟩
      have hne := pairCut_exterior_ne s 0 1 g hx
      fin_cases i <;> fin_cases j
      · exact hij rfl
      · exact hne h
      · exact hne h.symm
      · exact hij rfl
    have hs := hg.of_isClosed_subset (isClosed_tsupport _) (pairCut_exterior_subset s 0 1 g)
    have h₀ := ((hk 2 (fun _ => 0)).2 _ hs hd).2
    simp only [map_sub,pair_zero hz,Complex.ofReal_zero,zero_mul,integral_zero] at h₀
    exact (sub_eq_zero.mp h₀).symm
  exact tendsto_nhds_unique tendsto_const_nhds ((hm.trace_zero (fun _ => 0) hg ht).congr he)

theorem variance_of_contact (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hQ : Q ∈ clusterLaws ν S f)
    (hz : ∀ x y : Point 2, x ≠ y → kernel Q 2 ![0,0] ![x,y] = 0) (g : RealTest) :
    (∫ x, f x ^ 2) * (∫ ω, (ω (componentTest 0 g)) ^ 2 ∂Q.toMeasure) = ∫ x, g x ^ 2 := by
  obtain ⟨M,hM,hm⟩ := Separate.exists_fromMesh hν hS hf hQ
  obtain ⟨N,_,hn,hk,_⟩ := Equator.Magnetic.reconstructs hν hS hf hQ
  obtain rfl := hM.unique hn.1
  have hh := Separate.trace_identity (M 2 (fun _ => 0)) (trace_zero hm hk hz)
    (productTest fun _ : Fin 2 => g) (productTest fun _ : Fin 2 => f)
  apply Complex.ofReal_injective
  simpa only [Observation.trace_value,moment_product hM,mixedMoment,Fin.prod_const,
    (cluster_unit hν hS hf hQ).2,Complex.ofReal_one,mul_one,Complex.ofReal_mul] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing
