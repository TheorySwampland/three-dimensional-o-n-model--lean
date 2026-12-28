module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Bottom
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Contact.Site
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Bound

/-! The two forms of spatial averaging. A cut magnetic product depends on
the stress center. Once the product has been restored it is common to
every translate, allowing a single second moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology InnerProductSpace ContDiff

namespace ContactGrid

variable {n r r' t : ℕ} {b : Spacing} {x : Site}
    {Z : Finset Site} {q : Site → ℝ} {Y : Fin n → Finset Site} {g : Fin n → Site → ℝ}
    {l : Fin n → Fin 2} {R d M P U C L : ℝ} {X H : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}

def centerAverage (b : Spacing) (Z : Finset Site) (q F : Site → ℝ) : ℝ :=
  ∑ x ∈ Z, b.val ^ 3 * q x * F x

structure CenterBound (b : Spacing) (Z : Finset Site) (q : Site → ℝ) (P : ℝ) : Prop where
  pos : 0 < P
  mass : ∑ x ∈ Z, b.val ^ 3 * |q x| ≤ P
  square : ∑ x ∈ Z, b.val ^ 3 * q x ^ 2 ≤ P ^ 2

structure PacketData (b : Spacing) (R M : ℝ) (Z : Finset Site)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) : Prop where
  pos : 0 < M
  size : ∀ i y, y ∈ Y i → |g i y| ≤ M
  origin : Region b R 0 Y
  region : ∀ x ∈ Z, Region b R x Y

theorem CenterBound.bound (hq : CenterBound b Z q P) {F : Site → ℝ}
    (hC : 0 ≤ C) (hF : ∀ x ∈ Z, |F x| ≤ C) :
    |centerAverage b Z q F| ≤ P * C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hq.mass hC)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg b.property.le _)]
  exact mul_le_mul_of_nonneg_left (hF x hx)
    (mul_nonneg (pow_nonneg b.property.le _) (abs_nonneg _))

theorem CenterBound.change (hq : CenterBound b Z q P) {F G : Site → ℝ}
    (hC : 0 ≤ C) (hF : ∀ x ∈ Z, |F x - G x| ≤ C) :
    |centerAverage b Z q F - centerAverage b Z q G| ≤ P * C := by
  simpa only [centerAverage, mul_sub, Finset.sum_sub_distrib] using
    hq.bound (F := fun x => F x - G x) hC hF

def cutPairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Z : Finset Site) (q : Site → ℝ) (Y : Fin n → Finset Site)
    (g : Fin n → Site → ℝ) (r : ℕ) : ℝ :=
  centerAverage b Z q (fun x => packetMoment ν X z b l x Y (cutWeight r x g))

def fullPairing (ν : ProbabilityMeasure (SpinConfiguration 2)) (X : Observable)
    (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Z : Finset Site) (q : Site → ℝ) (Y : Fin n → Finset Site)
    (g : Fin n → Site → ℝ) : ℝ :=
  centerAverage b Z q (fun x => packetMoment ν X z b l x Y g)

def spatialMean (b : Spacing) (Z : Finset Site) (q : Site → ℝ) (X : Observable) : Observable :=
  fun σ => ∑ x ∈ Z, b.val ^ 3 * q x * X (QFTInfra.Lattice.MaximalCorrelation.translate x σ)

theorem spatialMean_bounded (hX : IsBoundedObservable X) (b : Spacing)
    (Z : Finset Site) (q : Site → ℝ) : IsBoundedObservable (spatialMean b Z q X) := by
  let F (x : Site) : Observable :=
    (b.val ^ 3 * q x) • (fun σ => X (QFTInfra.Lattice.MaximalCorrelation.translate x σ))
  have he : spatialMean b Z q X = ∑ x ∈ Z, F x := by
    funext σ
    simp only [spatialMean, F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he]
  exact IsBoundedObservable.finsetSum F (fun x => (hX.translate x).smul _) Z

theorem cutPairing_split (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (hH : IsBoundedObservable H) (z : Spacing → Spacing)
    (b : Spacing) (l : Fin n → Fin 2) (Z : Finset Site) (q : Site → ℝ)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) (r : ℕ) :
    cutPairing ν X z b l Z q Y g r = cutPairing ν H z b l Z q Y g r +
      cutPairing ν (X - H) z b l Z q Y g r := by
  have hp (x : Site) := packetMoment_add ν hH (hX.sub hH) z b l x Y (cutWeight r x g)
  simp only [show H + (X - H) = X by abel] at hp
  unfold cutPairing centerAverage
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by simp only [hp x, mul_add]

theorem cutPairing_smul (ν : ProbabilityMeasure (SpinConfiguration 2)) (c : ℝ)
    (X : Observable) (z : Spacing → Spacing) (b : Spacing) (l : Fin n → Fin 2)
    (Z : Finset Site) (q : Site → ℝ) (Y : Fin n → Finset Site)
    (g : Fin n → Site → ℝ) (r : ℕ) :
    cutPairing ν (c • X) z b l Z q Y g r = c * cutPairing ν X z b l Z q Y g r := by
  simp only [cutPairing, centerAverage, packetMoment_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem fullPairing_integral (ν : ProbabilityMeasure (SpinConfiguration 2))
    (hX : IsBoundedObservable X) (z : Spacing → Spacing) (b : Spacing)
    (l : Fin n → Fin 2) (Z : Finset Site) (q : Site → ℝ)
    (Y : Fin n → Finset Site) (g : Fin n → Site → ℝ) :
    fullPairing ν X z b l Z q Y g =
      ∫ σ, spatialMean b Z q X σ * packet z b l Y g σ ∂ν.toMeasure := by
  have hi (x : Site) :=
    (((hX.translate x).smul (b.val ^ 3 * q x)).mul (packet_bounded z b l Y g)).integrable ν
  simp only [fullPairing, centerAverage, spatialMean, Finset.sum_mul]
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  rw [integral_finsetSum _ (fun x _ => hi x)]
  simp only [mul_assoc, integral_const_mul, packetMoment]

end ContactGrid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
