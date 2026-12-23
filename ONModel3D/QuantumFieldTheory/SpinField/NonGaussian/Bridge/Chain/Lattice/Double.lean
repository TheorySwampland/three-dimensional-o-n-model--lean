module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice.Arm

/-! Exchange identities for words with doubles and ordinary legs in the free state. A double is opened into its two halves, and each half is exchanged with an opposite leg. The same exchange gives strict positivity of the four-leg word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open StatisticalMechanics.PhaseDiagram.XY
open Dipole (corr corr_dipole corr_inv corr_one corr_nonneg)
open scoped Topology
variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Compare two words after moving everything to the additive group. -/
theorem word_eq {G : Type*} [CommGroup G] {a b : G} (h : Additive.ofMul a = Additive.ofMul b) : a = b :=
  Additive.ofMul.injective h

/-- One double of each sign and one leg of each sign. -/
def mixed (ν : ProbabilityMeasure (SpinConfiguration 2)) (y x a b : Site) : ℝ :=
  corr ν (evaluation y^2 * evaluation a / (evaluation x^2 * evaluation b))

/-- Two positive doubles against one negative double and two negative legs. -/
def triple (ν : ProbabilityMeasure (SpinConfiguration 2)) (y y' x c d : Site) : ℝ :=
  corr ν (evaluation y^2 * evaluation y'^2 / (evaluation x^2 * evaluation c * evaluation d))

/-- Two positive legs against two negative legs. -/
def crossed (ν : ProbabilityMeasure (SpinConfiguration 2)) (y y' p r : Site) : ℝ :=
  corr ν (evaluation y * evaluation y' / (evaluation p * evaluation r))

/-- A positive double and a positive leg against three negative legs. -/
def loaded (ν : ProbabilityMeasure (SpinConfiguration 2)) (y y' p q r : Site) : ℝ :=
  corr ν (evaluation y^2 * evaluation y' / (evaluation p * evaluation q * evaluation r))

theorem crossed_nonneg (hν : IsFreeBoundaryState betaChi ν) (y y' p r : Site) : 0 ≤ crossed ν y y' p r :=
  corr_nonneg hν _

theorem crossed_comm (y y' p r : Site) : crossed ν y y' p r = crossed ν y' y p r := by
  rw [crossed,crossed,mul_comm (evaluation y)]

theorem crossed_meet (y y' x : Site) : crossed ν y y' x x = vertex ν y y' x := by
  rw [crossed,vertex,sq]

theorem vertex_double (hν : IsFreeBoundaryState betaChi ν) (y x : Site) : vertex ν x x y = Charge.kernel ν (y-x) := by
  rw [vertex,← corr_inv,inv_div,← sq,← div_pow,← Charge.integral_kernel hν y x]
  rfl

theorem leg_open (y p q : Site) : Harmonic.Row.leg ν (evaluation y / evaluation p) y q = vertex ν p q y := by
  rw [Harmonic.Row.leg,vertex,← corr_inv]
  congr 1
  apply word_eq
  simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
  abel

theorem leg_cross (y y' p r : Site) : Harmonic.Row.leg ν (evaluation y / evaluation p) y' r = crossed ν y y' p r := by
  rw [Harmonic.Row.leg,crossed]
  congr 1
  apply word_eq
  simp only [ofMul_mul,ofMul_div]
  abel

theorem crossed_upper (hν : IsFreeBoundaryState betaChi ν) (y y' p r : Site) :
    crossed ν y y' p r ≤ twoPoint ν (y-p) * twoPoint ν (y'-r) + twoPoint ν (y-r) * twoPoint ν (y'-p) := by
  have h := Harmonic.Row.upper hν 1 y p y' r
  simp only [Harmonic.Row.leg,one_mul,corr_one,mul_one,corr_dipole hν] at h
  have e := leg_cross (ν := ν) y y' p r
  rw [Harmonic.Row.leg] at e
  rwa [e] at h

/-- Open one half of the double against the last two legs. -/
theorem loaded_exchange (hν : IsFreeBoundaryState betaChi ν) (y y' p q r : Site) :
    loaded ν y y' p q r * twoPoint ν (y-p) ≤
      vertex ν p q y * crossed ν y y' p r + vertex ν p r y * crossed ν y y' p q := by
  have h := Harmonic.Row.upper hν (evaluation y / evaluation p) y q y' r
  rw [leg_open,leg_cross,leg_open,leg_cross,corr_dipole hν,Harmonic.Row.leg] at h
  have e : evaluation y / evaluation p * evaluation y / evaluation q * evaluation y' / evaluation r =
      evaluation y^2 * evaluation y' / (evaluation p * evaluation q * evaluation r) := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  rwa [e] at h

theorem mixed_exchange (hν : IsFreeBoundaryState betaChi ν) (y x a b : Site) :
    mixed ν y x a b * twoPoint ν (y-x) ≤
      Charge.kernel ν (y-x) * crossed ν y a x b + vertex ν x b y * vertex ν y a x := by
  have h := loaded_exchange hν y a x x b
  rw [vertex_double hν,crossed_meet] at h
  rwa [mixed,sq (evaluation x)]

/-- Open one half of each positive double against the negative double and one leg. -/
theorem triple_exchange (hν : IsFreeBoundaryState betaChi ν) (y y' x c d : Site) :
    triple ν y y' x c d * crossed ν y y' x d ≤
      loaded ν y y' x x d * loaded ν y' y x d c + loaded ν y y' x d c * loaded ν y' y x x d := by
  have h := Harmonic.Row.upper hν (evaluation y * evaluation y' / (evaluation x * evaluation d)) y x y' c
  simp only [Harmonic.Row.leg] at h
  have e₁ : evaluation y * evaluation y' / (evaluation x * evaluation d) * evaluation y / evaluation x *
      evaluation y' / evaluation c = evaluation y^2 * evaluation y'^2 / (evaluation x^2 * evaluation c * evaluation d) := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  have e₂ (y y' : Site) : evaluation y * evaluation y' / (evaluation x * evaluation d) * evaluation y / evaluation x =
      evaluation y^2 * evaluation y' / (evaluation x * evaluation x * evaluation d) := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  have e₃ (y y' : Site) : evaluation y * evaluation y' / (evaluation x * evaluation d) * evaluation y / evaluation c =
      evaluation y^2 * evaluation y' / (evaluation x * evaluation d * evaluation c) := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  rw [e₁,e₂ y y',e₃ y y',mul_comm (evaluation y) (evaluation y'),e₃ y' y,e₂ y' y] at h
  rw [triple,crossed,loaded,loaded,loaded,loaded,mul_comm (evaluation y) (evaluation y')]
  exact h

theorem vertex_lower (hν : IsFreeBoundaryState betaChi ν) (y y' x : Site) :
    twoPoint ν (y-x) * Charge.kernel ν (y'-x) ≤ 2 * (vertex ν y y' x * twoPoint ν (y'-x)) := by
  have h := Harmonic.Row.upper hν (evaluation y / evaluation x) y' x y' y
  rw [leg_cross,leg_cross,crossed_meet,corr_dipole hν] at h
  have e₁ : Harmonic.Row.leg ν (evaluation y / evaluation x * evaluation y' / evaluation x) y' y = Charge.kernel ν (y'-x) := by
    rw [← vertex_double hν,vertex,← corr_inv,Harmonic.Row.leg]
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have e₂ : crossed ν y y' x y = twoPoint ν (y'-x) := by
    rw [← corr_dipole hν,crossed]
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div]
    abel
  rw [e₁,e₂] at h
  linarith only [h]

theorem crossed_lower (hν : IsFreeBoundaryState betaChi ν) (y y' x d : Site) :
    twoPoint ν (y'-d) * vertex ν y y' x ≤ 2 * (crossed ν y y' x d * twoPoint ν (y'-x)) := by
  have h := Harmonic.Row.upper hν (evaluation y' / evaluation d) y x d x
  have e₁ : Harmonic.Row.leg ν (evaluation y' / evaluation d * evaluation y / evaluation x) d x = vertex ν y y' x := by
    rw [Harmonic.Row.leg,vertex]
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  have e₂ : Harmonic.Row.leg ν (evaluation y' / evaluation d) y x = crossed ν y y' x d := by
    rw [Harmonic.Row.leg,crossed]
    congr 1
    apply word_eq
    simp only [ofMul_mul,ofMul_div]
    abel
  have e₃ : Harmonic.Row.leg ν (evaluation y' / evaluation d) d x = twoPoint ν (y'-x) := by
    rw [Harmonic.Row.leg,div_mul_cancel,corr_dipole hν]
  rw [e₁,e₂,e₃,corr_dipole hν] at h
  linarith only [h]

/-- The four-leg word never vanishes. -/
theorem crossed_pos (hν : IsFreeBoundaryState betaChi ν) (y y' x d : Site) : 0 < crossed ν y y' x d := by
  have hp (z : Site) : 0 < twoPoint ν z := Harmonic.Pair.positive hν .magnetic z
  have hk : 0 < Charge.kernel ν (y'-x) := Harmonic.Pair.positive hν .double _
  have h₁ : 0 < vertex ν y y' x := by
    have h := (mul_pos (hp (y-x)) hk).trans_le (vertex_lower hν y y' x)
    exact pos_of_mul_pos_left (pos_of_mul_pos_right h two_pos.le) (hp _).le
  have h := (mul_pos (hp (y'-d)) h₁).trans_le (crossed_lower hν y y' x d)
  exact pos_of_mul_pos_left (pos_of_mul_pos_right h two_pos.le) (hp _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
end
