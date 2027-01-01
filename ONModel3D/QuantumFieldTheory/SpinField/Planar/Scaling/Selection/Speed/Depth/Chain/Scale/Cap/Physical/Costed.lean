module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Spacious

/-! The cost of the long frame may be chosen after its two
exterior lists and its leg unit have already been fixed. This lets
the arm estimates choose a common operator bound before recording. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Network Filter
open Eliminate (low Label averaged)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Radial.Magnetic.Word
open scoped Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {b r : ℕ}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {β s₀ ℓ : ℝ} {H : ℝ → ℝ} {J : ℕ → ℝ}
    {X : Type*} [NormedAddCommGroup X] {x : ℕ → X}

set_option maxHeartbeats 600000 in
theorem Layout.costed (l : Layout hν S p s e u)
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    (hJ : Common (Depth.visit ν S p Q s₀ ℓ) (Radial.Measured.cost x (Speed.cost H β s₀ ℓ) 1) J)
    (hb : 1 < b) :
    let c := averaged s.system s.orthogonal e l.c
    ∀ᶠ j : ℕ in atTop, 0 < j ∧ ∃ d₀ : κ → Outside →₀ ℝ,
      let d := averaged s.system s.orthogonal e d₀
      Wall hν S p s l.R e c d l.A l.M l.C l.δ (b^j) ∧
      ∀ᶠ k : ℕ in atTop, ∀ᶠ T : ℝ in atTop,
      ∃ t : Template s e u y l.R l.A b j c d, t.frame.ends.unit.val = ((b:ℝ)^k)⁻¹ ∧
        t.frame.cost = T ∧ Flow.Room.Spacious t.frame t.tuning t.frame.bound ∧ ∀ γ ≥ (0:ℝ), ∃ z,
        Recorded hν S p l.R e c d l.A (b^j) t.frame s₀ ℓ
          (Radial.Measured.cost x (Speed.cost H β s₀ ℓ) 1) J γ z := by
  intro c
  filter_upwards [l.later b hb] with j h
  obtain ⟨hj,d₀,hw⟩ := h
  refine ⟨hj,d₀,hw,?_⟩
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  filter_upwards [hw.calibrated u y hS hp hQ l.small l.span l.mass l.cost l.positive.1
    hℓ hβ hH hv hd hJ hb' hj.ne' (Nat.cast_pow _ _).symm] with k hk
  filter_upwards [hk] with T ht
  obtain ⟨hT,ht⟩ := ht
  let a := Flow.configure Δ l.A c (averaged s.system s.orthogonal e d₀) hb' hj.ne' hT
  obtain ⟨N,hn,hs,hample⟩ := Flow.Room.prepareWide (a.frame k 0 le_rfl)
  obtain ⟨K,⟨hK,⟨z⟩,hz⟩,hamp⟩ := ((ht N hn hs).and hample).exists
  exact ⟨Template.of_result l.small hb' hj.ne' hT k hK N hn z,rfl,rfl,hamp,hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
