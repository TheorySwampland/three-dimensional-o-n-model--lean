module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Reading

/-! Keep the two detector slots in their original orientation. Their sum
has the prescribed normalization and recovers the ordinary metric. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal Measured MvPowerSeries
open Reference (Letters)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue read origin)
open scoped Topology

variable {ι α A : Type} [Fintype ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    {p : Pattern A → MvPowerSeries ι ℝ}

namespace Reflection

variable [Fintype A] [MeasurableSpace A]

/-- A single orientation, before adding the transposed reading. -/
def oriented (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (H : Kernel A ℝ) (i j : ι) : ℝ :=
  ∑ z, frequency q ⟨H.joint,z⟩ * (testColumn H.input (H.left z) (origin ι ∘ variation p i) *
    testColumn H.input (H.right z) (origin ι ∘ variation p j))

omit [Fintype ι] in
theorem both (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (H : Kernel A ℝ) (i j : ι) :
    H.pair (frequency q) (origin ι ∘ variation p i) (origin ι ∘ variation p j) =
      oriented q p H i j + oriented q p H j i := by
  rw [Kernel.pair_apply,oriented,oriented,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

variable [DecidableEq ι] {q : Letters A} {Y : ℕ → Table ι ℝ}

/-- Only one orientation is compared with the raw lattice readings.
The ordinary comparison tolerates a vanishing discrepancy in every entry. -/
structure Report (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ) (T : Observation ι α)
    (F : ι → MvPowerSeries ι ℝ) (hz : ∀ i, constantCoeff (F i) = 0)
    (Y : ℕ → Table ι ℝ) (M : ℕ) where
  observations : Cotangent.Record T F hz M
  base : ℕ → Kernel A (QuotientRing ι F M)
  next : ℕ → Kernel A (QuotientRing ι F M)
  step : ℝ
  step_ne : step ≠ 0
  radius : ℕ → ℝ
  approach : Tendsto radius atTop (𝓝 1)
  outer : ∀ᶠ s in atTop, 1 < radius s
  comparison : ∀ i j, Tendsto (fun s =>
    2*oriented q p ((base s).changeRing (residue F M hz).toRingHom) i j - Y s i j)
    atTop (𝓝 0)
  observe : ∀ k ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet k,
    WardReadings ψ step p base next radius

theorem Report.test (r : Report q p T F hz Y M)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (hp : ∀ z, constantCoeff (p z) = frequency q z)
    (hg : ∀ i j, G i j = G j i)
    (ht : ∀ i j, Tendsto (fun s => Y s i j) atTop (𝓝 (G i j))) :
    Nonempty (Test F T hz G M) := by
  refine kernel_readout r.observations hd r.base r.next r.step_ne r.approach r.outer q hp ?_ r.observe
  have ha (i j) := (r.comparison i j).add (ht i j)
  intro i j
  have he := ((ha i j).add (ha j i)).const_mul ((2:ℝ)⁻¹)
  rw [zero_add,zero_add,hg j i,← two_mul,inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)] at he
  refine he.congr fun s => ?_
  rw [both,sub_add_cancel,sub_add_cancel,← mul_add,inv_mul_cancel_left₀ (by norm_num : (2:ℝ) ≠ 0)]

end Reflection

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
