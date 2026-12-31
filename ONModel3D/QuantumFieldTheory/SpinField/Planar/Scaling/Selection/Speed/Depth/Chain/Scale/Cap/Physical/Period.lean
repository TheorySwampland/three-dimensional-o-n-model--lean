module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Template

/-! The short period may be calibrated before choosing the letter
channel. The longer period uses the actual displacement price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)

variable {Q : FieldLaw 2} {Δ A : ℝ} {R : Spacing} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {r b j : ℕ}

open Filter NonGaussian
open Radial.Magnetic.Word
open scoped Topology

variable {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}
    {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hν : IsFreeBoundaryState betaChi ν}
    {M C δ : ℝ}

theorem Wall.short (h : Wall hν S p s R e c d A M C δ b)
    (hR : R.val < 1/4096) (hb : 1 < b) :
    Nonempty (Template s e u y R A b 1 c d) := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨T,hT,hw⟩ := h.weight.exists
  let a := Flow.configure Δ A c d hb' one_ne_zero hT
  obtain ⟨l,hl⟩ := (h.ready.result u y hb' one_ne_zero (pow_one _) hT hw).exists
  obtain ⟨N,hn,hs⟩ := (a.frame l 0 le_rfl).tuning
  obtain ⟨K,hK,⟨z⟩⟩ := (hl N hn hs).exists
  exact ⟨Template.of_result hR hb' one_ne_zero hT l hK N hn z⟩

variable {β s₀ ℓ : ℝ} {H : ℝ → ℝ} {J : ℕ → ℝ}
    {X : Type*} [NormedAddCommGroup X] {x : ℕ → X}

theorem Wall.long (h : Wall hν S p s R e c d A M C δ (b^j))
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hR : R.val < 1/4096) (hRA : 2 ≤ R.val * A) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    (hJ : Common (Depth.visit ν S p Q s₀ ℓ) (Radial.Measured.cost x (cost H β s₀ ℓ) 1) J)
    (hb : 1 < b) (hj : j ≠ 0) :
    ∃ t : Template s e u y R A b j c d, ∀ γ ≥ (0:ℝ), ∃ z,
      Recorded hν S p R e c d A (b^j) t.frame s₀ ℓ
        (Radial.Measured.cost x (cost H β s₀ ℓ) 1) J γ z := by
  have hb' : 1 < (b:ℝ) := by exact_mod_cast hb
  obtain ⟨l,hl⟩ := (h.calibrated u y hS hp hQ hR hRA hM hC hδ hℓ hβ hH hv hd hJ
    hb' hj (Nat.cast_pow _ _).symm).exists
  obtain ⟨T,hT,ht⟩ := hl.exists
  let a := Flow.configure Δ A c d hb' hj hT
  obtain ⟨N,hn,hs⟩ := (a.frame l 0 le_rfl).tuning
  obtain ⟨K,hK,⟨z⟩,hz⟩ := (ht N hn hs).exists
  exact ⟨Template.of_result hR hb' hj hT l hK N hn z,hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
