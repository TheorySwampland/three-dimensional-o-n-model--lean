module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Independent

/-! # Conditional independence along a coupled approximation -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation

open MeasureTheory Filter
open Critical Scaling NonGaussian QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

open Strong.Magnetic (Window info)
open Strong.Mesh (field)
variable {U V W : Set (Point 2)}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}

/-- If a nonzero covariance remained after observing the whole open region,
one could enlarge each candidate separately until it retained this covariance.
There are finitely many candidates, so their lattice covariances would then
all be bounded away from zero at the same mesh. -/
theorem factor (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hW : IsOpen W) (hu : Disjoint U W) (hv : Disjoint V W) (hs : Separates W U V) :
    Split μ U V W := by
  intro f k
  let X := fun ω : Field 2 => Real.exp (ω f.val)
  let Y := fun ω : Field 2 => Real.exp (ω k.val)
  let e (D : Set (Point 2)) := error μ.toMeasure (info D) X Y
  refine error_zero (Transfer.memLp hν hS ha h hμ f.property.1)
    (Transfer.memLp hν hS ha h hμ k.property.1) (le_antisymm ?_ error_nonneg)
  change e W ≤ 0
  by_contra! hpos
  let ε := e W / 2
  have hε : 0 < ε := half_pos hpos
  obtain ⟨N,B,hB,hselect⟩ := physical hν hS ha h hμ hW hu hv hs f k hε
  have hx (s) : ∃ D, Patch W D ∧ B s ⊆ D ∧ ε < e D := by
    obtain ⟨D,hd,hi,ht'⟩ := Transfer.fill hν hS ha h hμ hW (hB s) f.property.1 k.property.1
    obtain ⟨n,hn⟩ := (ht'.eventually_const_lt (half_lt_self hpos)).exists
    exact ⟨D n,hd n,hi n,hn⟩
  choose D hd hi he using hx
  have hmesh := eventually_all.mpr fun s => (Transfer.tendsto_error hν hS ha h hμ
    hp hl hG hg ht (hd s) f.property.1 k.property.1).eventually_const_lt (he s)
  obtain ⟨i,hlow,s,hhigh⟩ := (hmesh.and (hselect D hd hi)).exists
  exact (hlow s).not_ge hhigh.le

theorem coupled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hW : IsOpen W) (hu : Disjoint U W) (hv : Disjoint V W) (hs : Separates W U V) :
    Conditional μ U V W :=
  Independent.conditional (fun _ hf => Transfer.memLp hν hS ha h hμ hf)
    (factor hν hS ha h hμ hp hl hG hg ht hW hu hv hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation
end
