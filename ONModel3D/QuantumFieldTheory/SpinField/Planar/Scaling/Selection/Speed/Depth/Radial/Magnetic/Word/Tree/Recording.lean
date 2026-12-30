module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Borel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Certified
import Mathlib.Tactic.NormNum

/-! A single table of measured values is chosen on every visit to the
cluster law. The endpoint cost can be fixed after the wall bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (Room actual)

variable {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

theorem recording (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * A)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q) (hq : (B:ℝ)^(-b) ≤ q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C b B i (F i) (G i))
    (hq' : q ≤ Flow.markPrice B) {X : Type*} [NormedAddCommGroup X]
    {u : ℕ → ℝ} {v : ℕ → X} (hu : Meet.PositiveScale atTop u)
    (hd : ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[Depth.visit ν S p Q s₀ ℓ] v)
    (hr : Room (Depth.visit ν S p Q s₀ ℓ) (Measured.cost v u 1) (Meet.Weight.threshold w J) (actual w J)) :
    ∃ D ≥ (1:ℝ), ∀ Φ : Flow.Frame κ, Φ.protect = A → Φ.ratio.val = (B:ℝ) → D ≤ Φ.cost →
      ∀ γ ≥ (0:ℝ), ∃ z,
        Layer.Records (Depth.visit ν S p Q s₀ ℓ) Φ γ (Meet.Weight.threshold w J)
          (fun n => atTone hν e F G R (time s₀ ℓ n) A B Φ) z ∧
        Identify.Reads hν Φ γ (mesh s₀ ℓ) z ∧
        ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ t, Φ.size t ≤ Meet.Weight.threshold w J n →
          ∃ h : Fits R (time s₀ ℓ n) A B (drawing t.val.val),
            z n t = (Layer.load Φ γ t)⁻¹ * value hν e F G h := by
  obtain ⟨D,hD,h⟩ := tone_bound hν hS hp hQ hℓ hβ hH hv hw hc hA hB hR hRA hM hC hU hq hE
  refine ⟨D,hD,fun Φ hΦ hb hcost γ hγ => ?_⟩
  have hA' : 2 ≤ A := (by norm_num : (2:ℝ) ≤ 32).trans hA
  have hq₀ : 0 ≤ q := (Real.rpow_nonneg (Nat.cast_nonneg B) _).trans hq
  have hq₁ : q ≤ Flow.markPrice Φ.ratio.val := hb.symm ▸ hq'
  have hm (n) := measurable_atTone hν e F G R (time s₀ ℓ n) hA' hB Φ hΦ hb
  have hp' : ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ t, Φ.size t ≤ Meet.Weight.threshold w J n →
      |atTone hν e F G R (time s₀ ℓ n) A B Φ t| ≤ Layer.load Φ 0 t ∧
      (Flow.Plain t.val.val → atTone hν e F G R (time s₀ ℓ n) A B Φ t =
        Identify.lattice hν (mesh s₀ ℓ n) t.val.val) := by
    filter_upwards [h Φ hΦ hb] with n hn t ht
    obtain ⟨hf,hl,he⟩ := hn t ht
    rw [atTone,read_eq hν e F G hf]
    exact ⟨hl.trans (Layer.price_le (zero_le_one.trans hD) hcost hq₀ hq₁ t),he⟩
  obtain ⟨z,hz,hz'⟩ := Layer.recording hν hu hd hr hγ hm hp'
  refine ⟨z,hz,hz',?_⟩
  filter_upwards [h Φ hΦ hb,hz.active] with n hn he t ht
  obtain ⟨hf,_⟩ := hn t ht
  refine ⟨hf,?_⟩
  simpa only [atTone,read_eq hν e F G hf] using he t ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
