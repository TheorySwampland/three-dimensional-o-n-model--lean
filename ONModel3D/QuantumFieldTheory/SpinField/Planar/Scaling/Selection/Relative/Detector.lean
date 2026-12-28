module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Detector.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Radial.Match

/-! It suffices to test the axial velocity on finite polynomial
responses centered at the actual word law. The base readings are
fixed by the input lattice sequence. There is no extra assumption
of the existence of a two-mark kernel on the letter space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector

open Module MvPowerSeries Filter Reference
open UniqueCFT.Rigidity.Arc (QuotientRing RealJet)
open scoped Topology

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [Fintype ι]
    {q : Letters A} {p : Pattern A → MvPowerSeries ι ℝ}
    {Y : ℕ → ι → ι → ℝ} {G : ι → ι → ℝ}

def Covariant (q : Letters A) (p : Pattern A → MvPowerSeries ι ℝ)
    (F : ι → MvPowerSeries ι ℝ) (Y : ℕ → ι → ι → ℝ) : Prop :=
  ∀ M : ℕ, ∃ P : ℕ → ι → ι → Scalar.Probe A,
    ∀ n ≤ M, ∀ ψ : QuotientRing ι F M →ₐ[ℝ] RealJet n, ∃ τ : ℝ, τ ≠ 0 ∧
      Axis.Along τ (Axis.advance ψ) (fun s i j => (ψ (anchor q p F M (Y s) (P s) i j)).val)

variable [Nonempty A] [MeasurableSingletonClass A] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℕ} {K : Channel c A} {D : Reference.Detector A E} {b : Basis ι ℝ E}

theorem Covariant.reports (h : Experiment K b D p q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i)
    (hs : ∀ i j, G i j = G j i)
    (ht : ∀ i j, Tendsto (fun s => Y s i j) atTop (𝓝 (G i j)))
    (ha : Covariant q p (force K b D p) Y) :
    Radial.Matches q p (force K b D p) h.zero Y := by
  intro M
  let F := force K b D p
  obtain ⟨P,hP⟩ := ha M
  let B := fun s => anchor q p F M (Y s) (P s)
  let H := fun s => realize b D p F M (B s)
  have hpos (x : Pattern A) : constantCoeff (p x) ≠ 0 := by
    rw [h.origin]
    obtain ⟨κ,hκ,hk⟩ := K.positive
    have hl := K.lower q hκ.le hk
    rw [h.fixed] at hl
    exact ((pow_pos hκ _).trans_le (hl.entries x.1 x.2)).ne'
  have he (s i j) : (H s).gram p i j = B s i j :=
    gram b D p F M _ (anchor_swap _ _ _ _ _ _) hpos t hx i j
  refine ⟨H,?_,?_⟩
  · intro i j
    refine (symmetry_limit hs ht i j).congr fun s => ?_
    rw [ordinary q p F M h.zero h.origin,he]
    exact congrArg (· - Y s i j) (anchor_base q p F M h.zero h.origin (Y s) (P s) i j).symm
  intro n hn ψ
  obtain ⟨τ,hτ,hv⟩ := hP n hn ψ
  refine ⟨τ,hτ,?_⟩
  have hh : Axis.table ψ p ∘ H = fun s i j => (ψ (B s i j)).val := by
    funext s i j
    rw [Function.comp_apply,Axis.table,he]
  rw [hh]
  exact hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Detector
