module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Intertwine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Reflection.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Detector.Anchor

/-! Take derivatives in letter coordinates. Both radius kernels and the
stationary mark lie in one quotient. Detector calibration is undone before
forming the observation table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal Measured MvPowerSeries Reference
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue read origin)
open scoped Topology

variable {ι α A : Type} [Fintype ι] {n M : ℕ} {F : ι → MvPowerSeries ι ℝ}
    {T : Observation ι α} {G : Table ι ℝ} {hz : ∀ i, constantCoeff (F i) = 0}
    {p : Pattern A → MvPowerSeries ι ℝ}

namespace Reflection

variable (ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n)

def inserted (p : Pattern A → MvPowerSeries ι ℝ) (u : Column ι n) : Pattern A → Jet ℂ n :=
  ∑ i, u i • (fun z => (ψ (Letter.tangent p F M i z)).val)

variable [Fintype A]

def measurement (p : Pattern A → MvPowerSeries ι ℝ) (H : Kernel A (QuotientRing ι F M))
    (u v : Column ι n) : Jet ℂ n :=
  let φ := (UniqueCFT.Rigidity.Arc.realForm n).val.comp ψ
  (H.changeRing φ.toRingHom).pair (φ ∘ read F M ∘ p) (inserted ψ p u) (inserted ψ p v)

theorem measurement_eq (p : Pattern A → MvPowerSeries ι ℝ) (H : Kernel A (QuotientRing ι F M))
    (u v : Column ι n) :
    measurement ψ p H u v = Axis.pair (project ψ (H.gram p)) u v := by
  let φ := (UniqueCFT.Rigidity.Arc.realForm n).val.comp ψ
  have he (i j : ι) :
      (H.changeRing φ.toRingHom).pair (φ ∘ read F M ∘ p)
        (φ ∘ Letter.tangent p F M i) (φ ∘ Letter.tangent p F M j) = φ (H.gram p i j) :=
    (H.map_pair φ.toRingHom (read F M ∘ p) (Letter.tangent p F M i) (Letter.tangent p F M j)).symm
  let H' := (H.changeRing φ.toRingHom).pair (φ ∘ read F M ∘ p)
  change H' (∑ i, u i • (φ ∘ Letter.tangent p F M i)) (∑ j, v j • (φ ∘ Letter.tangent p F M j)) =
    ∑ i, ∑ j, u i * v j * φ (H.gram p i j)
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold H'
  rw [smul_eq_mul,smul_eq_mul,← mul_assoc,mul_comm (v j) (u i),he]

/-- Both motions probe the same two-slot laws. The columns tested here are
the bare stationary coordinate derivatives, prior to detector calibration. -/
def WardReadings [DecidableEq ι] (τ : ℝ) (p : Pattern A → MvPowerSeries ι ℝ)
    (H J : ℕ → Kernel A (QuotientRing ι F M)) (r : ℕ → ℝ) : Prop :=
  let D := Axis.rate τ (Axis.advance ψ)
  ∀ i j : ι, ∀ a b : ℕ, a+b < n → ∀ L : Dual ℂ (Jet ℂ n),
    let u := (D^a) (Axis.unit i)
    let v := (D^b) (Axis.unit j)
    let d := fun s => (r s - 1)⁻¹ •
      ((r s ^ 6) • measurement ψ p (J s) u v - measurement ψ p (H s) u v)
    Tendsto (fun s => L (d s - (measurement ψ p (H s) (D u) v +
      measurement ψ p (H s) u (D v)))) atTop (𝓝 0) ∧
    Tendsto (fun s => L (d s - 2 • measurement ψ p (H s) u (D v))) atTop (𝓝 0)

theorem WardReadings.marked [DecidableEq ι] {τ : ℝ} {H J : ℕ → Kernel A (QuotientRing ι F M)}
    {r : ℕ → ℝ} (hu : WardReadings ψ τ p H J r)
    (hr : Tendsto r atTop (𝓝 1)) (hr' : ∀ᶠ s in atTop, 1 < r s) :
    Marked τ (Axis.advance ψ) Axis.unit (fun s => project ψ ((H s).gram p)) := by
  let B := fun s => project ψ ((H s).gram p)
  let C := fun s => project ψ ((J s).gram p)
  have ha : Radii τ (Axis.advance ψ) Axis.unit B r C := by
    refine ⟨hr,hr',?_⟩
    simpa only [WardReadings,measurement_eq] using hu
  exact ha.marked

end Reflection

open Reflection
variable [Fintype A] [DecidableEq ι] [MeasurableSpace A]

/-- A pair of physical kernels at each refinement. Calibration uses a
single inverse mark, chosen in the stationary quotient before taking jets. -/
theorem kernel_readout (u : Cotangent.Record T F hz M)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (H J : ℕ → Kernel A (QuotientRing ι F M)) {τ : ℝ} (ht : τ ≠ 0) {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 1)) (hr' : ∀ᶠ s in atTop, 1 < r s)
    (q : Letters A) (hp : ∀ z, constantCoeff (p z) = frequency q z)
    (hbase : ∀ i j, Tendsto (fun s =>
      ((H s).changeRing (residue F M hz).toRingHom).pair (frequency q)
        (origin ι ∘ variation p i) (origin ι ∘ variation p j)) atTop (𝓝 (G i j)))
    (hobs : ∀ k ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet k,
      WardReadings ψ τ p H J r) :
    Nonempty (Test F T hz G M) := by
  obtain ⟨R,hR⟩ := u.coframe
  let B := fun s => pull R ((H s).gram p)
  have hsym (s i j) : B s i j = B s j i :=
    swap R _ (fun _ _ => Kernel.pair_swap _ _ _ _) i j
  have ht' (i j) : Tendsto (fun s => residue F M hz (B s i j)) atTop (𝓝 (G i j)) :=
    (hbase i j).congr fun s => (Detector.ordinary q p F M hz hp (H s) i j).trans
      (residue_cancel ((H s).gram p) u.initial hR i j).symm
  apply u.test_of_marked hd B hsym ht'
  intro k hk ψ
  obtain ⟨_,hf⟩ := u.sense ψ hk
  rw [Cotangent.measured] at hf
  exact ⟨τ,ht,hf.marked hR ((hobs k hk ψ).marked ψ hr hr')⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
