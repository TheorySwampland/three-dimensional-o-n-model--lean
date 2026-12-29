module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving.Strong
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
import Mathlib.Tactic.Linarith

/-! A diagonal choice of lattice spacings compares the magnetic
predictions at varying faces to the prediction at the limiting faces. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open Critical NonGaussian Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Magnetic (info)
open Strong.Mesh (field)
open Block.Unit (Moving Rectangular)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {X : Field 2 → ℝ} {Z : ℕ → Ω → ℝ}
    {D : ℕ → Set (Point 2)} {U : Set (Point 2)}

/-- Each row uses a fixed continuum box. Its lattice approximation
can be taken sufficiently fine for the required error and still give
a vanishing mesh along the diagonal. -/
theorem diagonal (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (hr : ∀ᶠ n in atTop, Rectangular (D n))
    (hm : ∀ b : ℕ → Spacing, Vanishing b → Moving U b (fun n => location (b n) ⁻¹' D n))
    (hX : MemLp X 2 μ.toMeasure) (hZ : ∀ n, MemLp (Z n) 2 ν.toMeasure)
    (hx : Tendsto (fun n => ∫ ξ, (Z n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, ((μ.toMeasure[X | info (D n)]) ω -
        (μ.toMeasure[X | info U]) ω)^2 ∂μ.toMeasure) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε / 8 := by linarith only [he]
  let P (n k : ℕ) := ν.toMeasure[Z k | Cell.information (location (a k) ⁻¹' D n)]
  let Q (E : Set (Point 2)) := μ.toMeasure[X | info E]
  have row (n : ℕ) : ∃ k, n ≤ k ∧ (Rectangular (D n) →
      (∫ ξ, (P n k (π k ξ) - Q (D n) (G ξ))^2 ∂ρ) < ε / 8) := by
    by_cases hn : Rectangular (D n)
    · have hy := Block.Unit.Moving.single hν hS ha h hμ hp hl hG hg ht
        (hn.moving ha) hX hZ hx
      obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop n).and (hy.eventually_lt_const hd)).exists
      exact ⟨k,hk,fun _ => hk'⟩
    exact ⟨n,le_rfl,fun hr => (hn hr).elim⟩
  choose k hk he' using row
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hb : Vanishing (a ∘ k) := by
    unfold Vanishing at ha
    exact ha.comp hk'
  have hy := Block.Unit.Moving.single (π := π ∘ k) (Z := Z ∘ k)
    hν hS hb (h.comp hk') hμ (fun n => hp (k n)) (fun n => hl (k n))
    hG hg (fun f => (ht f).comp hk') (hm _ hb) hX (fun n => hZ (k n)) (hx.comp hk')
  have hmg : MeasurePreserving G ρ μ.toMeasure := ⟨hG,hg⟩
  have hQ (E) : MemLp (Q E) 2 μ.toMeasure := hX.condExp one_le_two
  filter_upwards [hr,hy.eventually_lt_const hd] with n hn he''
  have hmπ : MeasurePreserving (π (k n)) ρ ν.toMeasure := ⟨hp _,hl _⟩
  have hP : MemLp (P n (k n) ∘ π (k n)) 2 ρ :=
    ((hZ (k n)).condExp one_le_two).comp_measurePreserving hmπ
  have hbound := Strong.Coupling.chain ((hQ (D n)).comp_measurePreserving hmg)
    hP hP ((hQ U).comp_measurePreserving hmg)
  simp only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),integral_zero,
    add_zero] at hbound
  rw [Strong.Extension.transport hmg (hQ (D n)) (hQ U)] at hbound
  simp_rw [sub_sq_comm (Q (D n) (G _))] at hbound
  change (∫ ξ, (P n (k n) (π (k n) ξ) - Q U (G ξ))^2 ∂ρ) < ε / 8 at he''
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hbound.trans_lt (by linarith only [he' n hn,he'',he])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
