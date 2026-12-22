module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Compact
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Remove pair contacts from a fourth-cumulant witness. The near-pair
factorization for the joint mesh limit cancels the pairing on the
diagonal. The remaining pairings have two independent center positions,
even if the two-point distribution has a contact term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact

open Critical Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {F : Spacing → SpinConfiguration 2 → Field 2} {a : ℕ → Spacing}
  {μ : FieldLaw 2} {S : MomentFamily 2}

private theorem compact_bound (hν : Mesh.Input ν) (hj : JointMeshLimit ν F a μ S)
    (i : Fin 2)
    (hn : ∀ g, IsQuartet g → fourthCumulant μ (EuclideanSpace.single i 1) g ≤ 0)
    (hz : ∀ g : Fin 4 → RealTest, (∀ j, HasCompactSupport ⇑(g j)) →
      Pairwise (fun j k => Disjoint (tsupport ⇑(g j)) (tsupport ⇑(g k))) →
      fourthCumulant μ (EuclideanSpace.single i 1) g = 0)
    (f : RealTest) (hf : ∀ x, 0 ≤ f x) (hc : HasCompactSupport ⇑f) (ε : ℝ) (hε : 0 < ε) :
    -fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) ≤
      6 * (2 * (pairMoment μ i f f * ε) + ε) := by
  obtain ⟨δ, hδ, hsmall⟩ := small_pair hν hj i f hf hc ε hε
  obtain ⟨R, hR⟩ := hc.isBounded.exists_norm_le
  let D := SchwartzMap.seminorm ℝ 0 0 f ^ 2
  let l : Fin 2 → Fin (2 : ℕ+) := fun _ => i
  have ht := ((tendsto_const_nhds (x := contactConstant ⌈R⌉₊ D)).div_atTop
    tendsto_natCast_atTop_atTop).mul_const (wordSquare S l (tensor f f))
  have hu := ht.sqrt.const_mul 4
  rw [zero_mul, Real.sqrt_zero, mul_zero] at hu
  obtain ⟨s, hs, hgap⟩ := ((eventually_ge_atTop 16).and (hu.eventually_le_const hε)).exists
  have hs' : 0 < s := by omega
  let r := min ((s : ℝ)⁻¹ / 4) (δ / 6)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : 4 * r ≤ (s : ℝ)⁻¹ := by linarith only [show r ≤ (s : ℝ)⁻¹ / 4 from min_le_left _ _]
  have hr₂ : 6 * r ≤ δ := by linarith only [show r ≤ δ / 6 from min_le_right _ _]
  obtain ⟨w⟩ := exists_window hf hc hr
  have hnear := w.near (fun x hx => (hR x hx).trans (Nat.le_ceil R)) hr₁ hf
  have hb := hj.joint.contact_bound hν.reflected hν.positive hν.pressure hν.symmetric
    hj.vanishing hs hnear l l (tensor f f)
  have hp (k) : 0 ≤ pairMoment μ i (w.cell k) f :=
    pair_nonneg hν hj i _ f (w.nonneg k) hf
  have hq (k) : pairMoment μ i (w.neighbors k) f ≤ ε :=
    hsmall _ (w.neighbors_nonneg k) (w.neighbors_le k)
      (fun x hx y hy => (w.neighbors_diameter k x hx y hy).trans hr₂)
  exact (w.cover hj.moments i hn hz).trans (mul_le_mul_of_nonneg_left
    ((w.loss_le hj.moments i ε hp hq).trans (add_le_add le_rfl (hb.trans hgap))) (by norm_num))

/-- If the cumulant vanishes on every compact separated product, the
collision part cannot sustain a strictly negative repeated test. -/
theorem exists_separated (hν : Mesh.Input ν) (hj : JointMeshLimit ν F a μ S) (i : Fin 2)
    (hn : ∀ g, IsQuartet g → fourthCumulant μ (EuclideanSpace.single i 1) g ≤ 0)
    (h₀ : ∃ f : RealTest, f ≠ 0 ∧ (∀ x, 0 ≤ f x) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) (fun _ => f) < 0) :
    ∃ g : Fin 4 → RealTest, (∀ j, HasCompactSupport ⇑(g j)) ∧
      Pairwise (fun j k => Disjoint (tsupport ⇑(g j)) (tsupport ⇑(g k))) ∧
      fourthCumulant μ (EuclideanSpace.single i 1) g ≠ 0 := by
  obtain ⟨f, hf, hc, hneg⟩ := exists_compact hj.moments i h₀
  by_contra! hz
  have ht : Tendsto (fun ε : ℝ => 6 * (2 * (pairMoment μ i f f * ε) + ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero, add_zero] using
      (((hid.const_mul (pairMoment μ i f f)).const_mul 2).add hid).const_mul 6
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h := ge_of_tendsto ht (hpos.mono fun ε hε =>
    compact_bound hν hj i hn hz f hf hc ε hε)
  exact (neg_pos.mpr hneg).not_ge h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Wick.Contact
end
