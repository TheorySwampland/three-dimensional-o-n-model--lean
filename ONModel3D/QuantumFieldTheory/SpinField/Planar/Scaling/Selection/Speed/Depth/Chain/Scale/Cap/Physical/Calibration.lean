module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cost

/-! Use a single frame for the measured lattice table and the
continuum response. Set its cost after the leg unit is fixed. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label sampleMesh)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside diagram)
open Mobius.Table.Annular (kit)
open Diagram (Graph)
open Radial.Magnetic.Word
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ C M δ A : ℝ} {R : Spacing} {B : ℕ}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ 44)]
    {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

open Network.Diagram
open Radial.Magnetic.Word.Tree
open Meet.Weight (Room actual)
variable {β s₀ ℓ : ℝ} {H : ℝ → ℝ} {J : ℕ → ℝ} {s : Flow.Spectrum Q Δ}
    {X : Type*} [NormedAddCommGroup X] {x : ℕ → X}

open Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)

def Recorded (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (R : Spacing) (e : OrthonormalBasis κ ℝ (low Q Δ 44))
    (c : κ → Label (R.val/32) (R.val/16) →₀ ℝ) (d : κ → Outside →₀ ℝ)
    (A : ℝ) (B : ℕ) (Φ : Flow.Frame κ) (s₀ ℓ : ℝ) (w J : ℕ → ℝ)
    (γ : ℝ) (z : ℕ → Table.Map Φ.Tone) : Prop :=
    let l := Depth.visit ν S p Q s₀ ℓ
    let F := Short.inner hν R Φ.ends.unit Δ c
    let G := Short.outer hν R Φ.ends.unit Δ d
    Layer.Records l Φ γ (Meet.Weight.threshold w J)
      (fun n => atTone hν e F G R (time s₀ ℓ n) A B Φ) z ∧
    Identify.Reads hν Φ γ (mesh s₀ ℓ) z ∧
    (∀ᶠ n in l, ∀ t, Φ.size t ≤ Meet.Weight.threshold w J n →
      |atTone hν e F G R (time s₀ ℓ n) A B Φ t| ≤ Layer.load Φ 0 t) ∧
    ∀ᶠ n in l, ∀ t, Φ.size t ≤ Meet.Weight.threshold w J n →
      ∃ h : Fits R (time s₀ ℓ n) A B (drawing t.val.val),
        z n t = (Layer.load Φ γ t)⁻¹ * value hν e F G h

variable {ι : Type} [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {r j : ℕ} {b : ℝ}
    (u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44))
    (y : OrthonormalBasis (Fin r) ℝ (fixedEigen s.system s.orthogonal 3))

theorem Wall.calibrated (h : Wall hν S p s R e c d A M C δ B)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hR : R.val < 1/4096) (hRA : 2 ≤ R.val * A) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    (hJ : Common (Depth.visit ν S p Q s₀ ℓ) (Radial.Measured.cost x (cost H β s₀ ℓ) 1) J)
    (hb : 1 < b) (hj : j ≠ 0) (hB : b^j = B) :
    ∀ᶠ l : ℕ in atTop, ∀ᶠ T : ℝ in atTop, ∃ hT : 0 < T,
      let a := Flow.configure Δ A c d hb hj hT
      ∀ N : Flow.Tuning κ, N.finer ≠ 0 → (a.frame l 0 le_rfl).Soft N →
        ∀ᶠ K : ℝ in atTop, ∃ hK : 0 ≤ K,
          let Φ := a.frame l K hK
          Nonempty (Flow.Result s e u y c d Φ N) ∧
          ∀ γ ≥ (0:ℝ), ∃ z, Recorded hν S p R e c d A B Φ s₀ ℓ
            (Radial.Measured.cost x (cost H β s₀ ℓ) 1) J γ z := by
  filter_upwards [h.ready.after_unit u y hb hj hB] with l hl
  let τ := (Flow.configure Δ A c d hb hj zero_lt_one).legUnit l
  obtain ⟨D,_,hp'⟩ := h.record hS hp hQ hR hRA hM hC hδ hℓ hβ hH hv hd hJ τ
  filter_upwards [h.weight,eventually_ge_atTop D] with T ht hD
  refine ⟨ht.1,?_⟩
  intro a N hn hs
  filter_upwards [hl T ht.1 ht.2 N hn hs] with K hk
  obtain ⟨hK,hres⟩ := hk
  exact ⟨hK,hres,hp' (a.frame l K hK) rfl hB hD⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
