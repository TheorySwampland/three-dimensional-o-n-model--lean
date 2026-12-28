module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Posterior

/-! Real samples for a projective formal orbit. The initial law is
conditioned on entire finite words, including the support needed by
the block update. The weights used after the update are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter

open Reference Filter Module MvPowerSeries
open scoped Topology

variable {A ι E : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {c : ℕ}
    {K : Channel c A} {b : Basis ι ℝ E} {D : Detector A E}
    {p : Pattern A → MvPowerSeries ι ℝ} {q : Letters A}

theorem first_read (f : MvPowerSeries ι ℝ) (j : ι) :
    coeff (Finsupp.single j 1) f = constantCoeff (pderiv j f) := by
  simp only [← coeff_zero_eq_constantCoeff_apply,coeff_pderiv,zero_add,Finsupp.zero_apply,
    Nat.cast_zero,mul_one]

variable [Nonempty A]

def Projective.experiment (hp : Projective p) (hq : K.push q = q)
    (he : ∀ x, constantCoeff (p x) = frequency q x)
    (hc : Carries K p (force K b D p))
    (hd : ∀ i j, constantCoeff (pderiv j (force K b D p i)) = 0) :
    Experiment K b D p q where
  σ := Finset Site
  I := Pattern A
  l := atTop
  nonempty := inferInstance
  law _ := posterior hq
  weight := weights p
  before := hp.reads hq
  after := by
    intro x d
    dsimp only
    rw [← hc x]
    exact (hp.reads hq).next K x d
  base := by
    intro x
    rw [← he,← coeff_zero_eq_constantCoeff_apply]
    exact hp.reads hq x 0
  fixed := hq
  first := by
    intro i j
    have ht := (hp.reads hq).drift K b D i (Finsupp.single j 1)
    rw [first_read,hd] at ht
    exact ht

variable [Fintype ι] {F : ι → MvPowerSeries ι ℝ}

/-- Computation in detector coordinates forces the displacement of
a formal orbit to equal the measured difference of the two laws. -/
def Projective.of_orbit (hp : Projective p) (hq : K.push q = q)
    (he : ∀ x, constantCoeff (p x) = frequency q x)
    (hc : Carries K p F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hd : ∀ i j, constantCoeff (pderiv j (F i)) = 0)
    (t : ι → ℝ) (hx : ∀ i, column b D _ p i = C (t i) + X i) :
    Experiment K b D p q :=
  hp.experiment hq he (by rw [hc.force_eq hz t hx]; exact hc)
    (by rw [hc.force_eq hz t hx]; exact hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter
end
