module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Detector.Anchor

/-! Transfer the two-mark observations of one period to actual
letter kernels on the detector support. No independent reciprocity
of the letter update is assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Filter Module Terminal Measured MvPowerSeries
open Reference (Channel Letters)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Topology

variable {ι α A E : Type} [Fintype ι] [DecidableEq ι]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Observation ι α} {G : Table ι ℝ}
    {c : ℕ} {K : Channel c A} {b : Basis ι ℝ E}
    {D : Reference.Detector A E} {p : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}

theorem balanced (h : Experiment K b D p q)
    (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i)
    (ht : ∀ M, Nonempty (Test (force K b D p) T h.zero G M)) :
    Balanced K q p (force K b D p) h.zero G := by
  intro M
  obtain ⟨u⟩ := ht M
  let F := force K b D p
  let H := fun s => Detector.realize b D p F M (pull u.K (u.B s))
  have hp (x : Pattern A) : constantCoeff (p x) ≠ 0 := by
    rw [h.origin]
    obtain ⟨κ,hκ,hk⟩ := K.positive
    have hl := K.lower q hκ.le hk
    rw [h.fixed] at hl
    exact ((pow_pos hκ _).trans_le (hl.entries x.1 x.2)).ne'
  have he (s i j) : (H s).gram p i j = pull u.K (u.B s) i j :=
    Detector.gram b D p F M _ (swap _ _ (u.swap s)) hp t hx i j
  refine ⟨H,?_,?_⟩
  · intro i j
    refine (u.base i j).congr fun s => ?_
    rw [Detector.ordinary q p F M h.zero h.origin,he]
  intro n hn ψ i j L
  obtain ⟨_,hf,hc⟩ := u.sense n hn ψ
  refine (hc i j L).congr fun s => ?_
  rw [← Kernel.defect_eq _ h.carries h.zero,map_sub ψ,Subalgebra.coe_sub]
  simp only [he]
  rw [hf.transfer,hf.transfer]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
