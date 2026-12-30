module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Scope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree.Plain
import Mathlib.Tactic.NormNum

/-! All retained magnetic labels are realized on the actual lattice.
The per-endpoint bound is chosen before the table cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree

open Critical Filter Network StatisticalMechanics Stress.Fixed NonGaussian MeasureTheory Finset
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid)
open Network.Diagram
open Network.Eliminate.Wall (Test Outer)
open scoped Topology
open Network.Eliminate (low)
open Meet.Weight (actual)

variable {B : ℕ} {R : Spacing} {A : ℝ}
    {ν : Collision.State} {Q : FieldLaw 2} {Δ d : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ d)] {e : OrthonormalBasis κ ℝ (low Q Δ d)}
    {F : ∀ i, κ → Test i} {G : ℕ → κ → Outer}
    {S : LatticeFamily} {p : RealTest} {U : Set (FieldLaw 2)}
    {s₀ ℓ β b M C q : ℝ} {H : ℝ → ℝ} {w J : ℕ → ℝ}

abbrev drawing (w : Flow.Family) := Flow.draw (Flow.kinds w) w.2

omit [Fintype κ] in
theorem valid_tone (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (Φ : Flow.Frame κ) (hΦ : Φ.protect = A)
    (hb : Φ.ratio.val = (B:ℝ)) (t : Φ.Tone) :
    Valid A B (drawing t.val.val) := by
  have h₁ : 1 ≤ A := (by norm_num : (1:ℝ) ≤ 32).trans hA
  have h₂ : 1 ≤ (B:ℝ) := hb ▸ (show 1 ≤ Φ.ratio.val from one_le_pow₀ Φ.period_gt.le)
  refine Flow.valid_draw h₁ h₂ hB (fun _ => rfl) ?_
  rw [← hb,← hΦ]
  exact t.val.property.1

theorem tone_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hℓ : 0 < ℓ) (hβ : 0 < β) (hH : Envelope H ℓ)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (hw : Meet.PositiveScale (Depth.visit ν S p Q s₀ ℓ) w)
    (hc : Common (Depth.visit ν S p Q s₀ ℓ) w J)
    (hA : 32 ≤ A) (hB : A^2 < (B:ℝ)) (hR : R.val ≤ 1) (hRA : 2 ≤ R.val * A)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hU : U ∈ 𝓝 Q) (hq : (B:ℝ)^(-b) ≤ q)
    (hE : ∀ᶠ i in atTop, law ν S (probeUnit ν S p) (Eliminate.sampleMesh R i) ∈ U →
      Height.Effective e ν M C b B i (F i) (G i)) :
    ∃ D ≥ (1:ℝ), ∀ Φ : Flow.Frame κ, Φ.protect = A → Φ.ratio.val = (B:ℝ) →
      ∀ᶠ n in Depth.visit ν S p Q s₀ ℓ, ∀ t : Φ.Tone, Φ.size t ≤ Meet.Weight.threshold w J n →
        ∃ h : Fits R (time s₀ ℓ n) A B (drawing t.val.val),
          |value hν e F G h| ≤ Layer.price Φ D q t ∧
          (Flow.Plain t.val.val → value hν e F G h = Identify.lattice hν (mesh s₀ ℓ n) t.val.val) := by
  obtain ⟨D,hD,h⟩ := common_bound hν hS hp hQ hℓ hβ hH hv hw hc hA hB hR hRA hM hC hU hq hE
  refine ⟨D,hD,fun Φ hΦ hb => ?_⟩
  have ha := (Meet.Weight.separation hw hc.nonneg hc.room).2.1.bound one_pos
  filter_upwards [h (scope Φ),ha] with n hn hi t ht
  rw [one_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
  have hs : Φ.size t ≤ (actual w J n : ℝ) := ht.trans ((le_abs_self _).trans hi)
  obtain ⟨hf,hv'⟩ := hn _ (valid_tone hA hB Φ hΦ hb t) (drawing_within hb t hs)
  refine ⟨hf,?_,fun hu => plain hν e F G hf hu⟩
  rw [Flow.endpoints_form,Flow.marks_form] at hv'
  exact hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Tree
end
