module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Recording
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Price
import Mathlib.Tactic.Linarith

/-! Record the lattice table and its ordinary readings on one
visiting sequence with the measured detector cost. -/

public section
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

/-- The lattice table at the actual displacement cost, for all frame
costs beyond a fixed threshold. The reference unit is kept fixed. -/
theorem Wall.record (h : Wall hν S p s R e c d A M C δ B)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hR : R.val < 1/4096) (hRA : 2 ≤ R.val * A) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hδ : 0 < δ) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[Depth.visit ν S p Q s₀ ℓ] x)
    (hJ : Common (Depth.visit ν S p Q s₀ ℓ) (Radial.Measured.cost x (cost H β s₀ ℓ) 1) J)
    (τ : Spacing) :
    let l := Depth.visit ν S p Q s₀ ℓ
    let w := Radial.Measured.cost x (cost H β s₀ ℓ) 1
    let F := Short.inner hν R τ Δ c
    let G := Short.outer hν R τ Δ d
    ∃ D ≥ (1:ℝ), ∀ Φ : Flow.Frame κ, Φ.protect = A → Φ.ratio.val = (B:ℝ) → D ≤ Φ.cost →
      ∀ γ ≥ (0:ℝ), ∃ z,
        Layer.Records l Φ γ (Meet.Weight.threshold w J)
          (fun n => atTone hν e F G R (time s₀ ℓ n) A B Φ) z ∧
        Identify.Reads hν Φ γ (mesh s₀ ℓ) z ∧
        (∀ᶠ n in l, ∀ t, Φ.size t ≤ Meet.Weight.threshold w J n →
          |atTone hν e F G R (time s₀ ℓ n) A B Φ t| ≤ Layer.load Φ 0 t) ∧
        ∀ᶠ n in l, ∀ t, Φ.size t ≤ Meet.Weight.threshold w J n →
          ∃ h : Fits R (time s₀ ℓ n) A B (drawing t.val.val),
            z n t = (Layer.load Φ γ t)⁻¹ * value hν e F G h := by
  intro l w F G
  have hu : ∀ n, 0 < cost H β s₀ ℓ n := fun _ =>
    add_pos_of_nonneg_of_pos (hH.nonneg _) (error_pos _ _)
  have ht := hH.tendsto_cost s₀ hℓ hβ
  have hx : Tendsto x l (𝓝 0) := by
    obtain ⟨y,hy,he⟩ := hd
    exact (hy.mono_left inf_le_left).congr' he
  have hw : Meet.PositiveScale l w := positiveScale hu (ht.mono_left inf_le_left) hx Nat.one_pos
  obtain ⟨hr,hr',_⟩ := Meet.Weight.separation hw hJ.nonneg hJ.room
  have hroom : Room l w (Meet.Weight.threshold w J) (actual w J) :=
    Room.of_little hw hr hr' (.of_forall fun _ => Real.sqrt_nonneg _)
  obtain ⟨U,hU,hE⟩ := h.effective τ
  have hA := h.ready.protect
  have hB : 1 ≤ (B:ℝ) := by nlinarith only [hA,h.ready.ratio]
  have hq : (B:ℝ)^(-(3+6*δ)) ≤ (B:ℝ)^(-(3+4*δ)) :=
    Real.rpow_le_rpow_of_exponent_le hB (by linarith only [hδ])
  have ha : 32 ≤ A := by linarith only [hA]
  obtain ⟨D,hD,htone⟩ := tone_bound hν hS hp hQ hℓ hβ hH hv hw hJ ha
    h.ready.ratio (by linarith only [hR]) hRA hM hC hU hq hE
  refine ⟨D,hD,fun Φ hΦ hb hcost γ hγ => ?_⟩
  let q := (B:ℝ)^(-(3+4*δ))
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (Nat.cast_nonneg B) _
  have hq₁ : q ≤ Flow.markPrice Φ.ratio.val := hb.symm ▸ h.price
  have hm (n) := measurable_atTone hν e F G R (time s₀ ℓ n)
    ((by norm_num : (2:ℝ) ≤ 32).trans ha) h.ready.ratio Φ hΦ hb
  have hp' : ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ t, Φ.size t ≤ Meet.Weight.threshold w J n →
      |atTone hν e F G R (time s₀ ℓ n) A B Φ t| ≤ Layer.load Φ 0 t ∧
      (Flow.Plain t.val.val → atTone hν e F G R (time s₀ ℓ n) A B Φ t =
        Identify.lattice hν (mesh s₀ ℓ n) t.val.val) := by
    filter_upwards [htone Φ hΦ hb] with n hn t ht
    obtain ⟨hf,hl,he⟩ := hn t ht
    rw [atTone,read_eq hν e F G hf]
    exact ⟨hl.trans (Layer.price_le (zero_le_one.trans hD) hcost hq₀ hq₁ t),he⟩
  obtain ⟨z,hz,hz'⟩ := Layer.recording hν ⟨.of_forall hu,ht⟩ hd hroom hγ hm hp'
  refine ⟨z,hz,hz',hp'.mono fun _ hh t ht => (hh t ht).1,?_⟩
  filter_upwards [htone Φ hΦ hb,hz.active] with n hn he t ht
  obtain ⟨hf,_⟩ := hn t ht
  refine ⟨hf,?_⟩
  simpa only [atTone,read_eq hν e F G hf] using he t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
