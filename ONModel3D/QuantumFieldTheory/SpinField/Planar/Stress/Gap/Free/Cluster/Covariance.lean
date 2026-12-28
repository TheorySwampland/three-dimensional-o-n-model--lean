module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Offset

/-!
# A centered product on the joint lattice sequence

Keep the exterior letters in their original order. The expectation of
the enclosed group is subtracted on the lattice before taking the limit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

open Mesh.Grid (centered)

variable {b : Fin m → ι} {c : Fin k → ι} {v : Config 2 m} {w : Config 2 k}

def covariance (H : PointSource.Collection ι)
    (c : Fin k → ι) (b : Fin m → ι) (w : Config 2 k) (v : Config 2 m) : ℝ :=
  H (k+m) (Fin.append c b) (Fin.append w v) - H k c w * H m b v

def combined (ν : ProbabilityMeasure (SpinConfiguration 2)) (Y : ι → PointSource n)
    (c : Fin k → ι) (b : Fin m → ι) (v : Config 2 m) (j : ℕ) : Fin (k+1) → Observable :=
  Fin.cons (centered ν (word Y b v j)) (slots Y c j)

theorem integral_word (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (b : Fin m → ι) (hv : Function.Injective v) :
    Tendsto (fun j => ∫ ξ, word Y b v j ξ ∂ν.toMeasure) atTop (𝓝 (H m b v)) :=
  hH.tendsto b (x := grid n v) hv (Compact.representatives (mesh_vanishing.comp hn) v)

theorem centered_pairing (ν : ProbabilityMeasure (SpinConfiguration 2)) {X Z : Observable}
    (hx : IsBoundedObservable X) (hz : IsBoundedObservable Z) :
    pairing ν (centered ν Z) X = pairing ν X Z -
      (∫ ξ, X ξ ∂ν.toMeasure) * (∫ ξ, Z ξ ∂ν.toMeasure) := by
  simp only [pairing, centered, sub_mul]
  rw [integral_sub ((hz.mul hx).integrable ν) ((hx.integrable ν).const_mul _),
    integral_const_mul, mul_comm (∫ ξ, Z ξ ∂ν.toMeasure)]
  exact congrArg (· - _) (integral_congr_ae (.of_forall fun ξ => mul_comm (Z ξ) (X ξ)))

theorem limit (hn : Tendsto n atTop atTop) (hH : PointSource.Joint ν Y H)
    (c : Fin k → ι) (b : Fin m → ι) (hi : Function.Injective (Fin.append w v)) :
    Tendsto (fun j => Transfer.productWord ν (combined ν Y c b v j)
      (Fin.cons 0 (grid n w j))) atTop (𝓝 (covariance H c b w v)) := by
  obtain ⟨hw,hv,_⟩ := Fin.append_injective_iff.mp hi
  have ha := mesh_vanishing.comp hn
  have ht : Tendsto (fun j => pairing ν (word Y c w j) (word Y b v j)) atTop
      (𝓝 (H (k+m) (Fin.append c b) (Fin.append w v))) :=
    Tower.Charge.Magnetic.Mirror.Grid.joint hH c b hi (s := grid n w) (t := grid n v)
      (Compact.representatives ha w) (Compact.representatives ha v)
  refine (ht.sub ((integral_word hn hH c hw).mul (integral_word hn hH b hv))).congr fun j => ?_
  rw [← centered_pairing ν (word_bounded ..) (word_bounded ..)]
  have h₀ (ξ : SpinConfiguration 2) : QFTInfra.LatticeMaximalCorrelation.translate 0 ξ = ξ := by
    funext i
    simp [QFTInfra.LatticeMaximalCorrelation.translate]
  simp only [Transfer.productWord, Fin.prod_univ_succ, combined, Fin.cons_zero,
    Fin.cons_succ, h₀, pairing]
  rfl

theorem covariance_shift (hn : Tendsto n atTop atTop) (hν : IsFreeBoundaryState betaChi ν)
    (hH : PointSource.Joint ν Y H) (c : Fin k → ι) (b : Fin m → ι)
    (hi : Function.Injective (Fin.append w v)) (p : Point 2) :
    covariance H c b (fun i => w i + p) (fun i => v i + p) = covariance H c b w v := by
  obtain ⟨hw,hv,_⟩ := Fin.append_injective_iff.mp hi
  have he : Fin.append (fun i => w i + p) (fun i => v i + p) =
      (fun i => Fin.append w v i + p) := by
    funext i
    cases i using Fin.addCases <;> simp
  rw [covariance, he, hH.offset hν hn _ hi, hH.offset hν hn _ hw, hH.offset hν hn _ hv]
  rfl

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
