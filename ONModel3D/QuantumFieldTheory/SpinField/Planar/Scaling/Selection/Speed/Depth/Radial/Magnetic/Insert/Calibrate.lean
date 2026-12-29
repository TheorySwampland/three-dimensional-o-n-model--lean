module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Test

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert

open Critical NonGaussian Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Letter Letter.Period Letter.Packet.Field Module MvPowerSeries Measured
open Meet.Restart.Layer (unitTest)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing RealJet)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (read)
open scoped Classical Matrix

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

variable (B : Row v r → Fin r → Row v r)

/-- The physical variation before reading detector coordinates. -/
def differentiates : Prop :=
  ∀ M n (hn : n ≤ M) (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (x : Row v r),
    euler n (a.arcRead ψ (expectation s x)) =
      ∑ j, a.arcVelocity hn ψ j * a.arcRead ψ (expectation s (B x j))

def matrix : Matrix (Fin r) (Fin r) (MvPowerSeries (Fin r) ℝ) :=
  fun i j => expectation s (B (coordinate s a i) j)

def direction := normalize (matrix s a B) B

def finite (M : ℕ) (x : Row v r) := specialize s a M (expectation s x)

variable {B}

theorem initial (h : differentiates s a B) :
    (matrix s a B).map constantCoeff = 1 :=
  origin a _ (P₀ := fun i => expectation s (coordinate s a i))
    (fun M n hn ψ i => h M n hn ψ (coordinate s a i)) (coordinate_read s a)

def basis (h : differentiates s a B) (M : ℕ) :=
  change (R := Separated.Quotient a.drift M) (initial s a h) (specialize s a M).toRingHom

theorem entry (h : differentiates s a B) (M : ℕ) (i j : Fin r) :
    finite s a M (B (coordinate s a i) j) = (basis s a h M).val i j :=
  rfl

theorem split (h : differentiates s a B) (M : ℕ) (x : Row v r) (i : Fin r) :
    finite s a M (B x i) =
      ∑ j, finite s a M (direction s a B x j) * (basis s a h M).val j i := by
  have hx : B x i = ∑ j, matrix s a B j i • direction s a B x j :=
    recover (initial s a h) B x i
  rw [hx,finite,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,map_mul]
  exact mul_comm (specialize s a M (matrix s a B j i)) _

theorem along (h : differentiates s a B) {M n : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (x : Row v r) :
    euler n (Separated.along hn ψ (finite s a M x)) =
      ∑ i, Separated.along hn ψ (finite s a M (B x i)) *
        ((Separated.along hn ψ).mapMatrix (a.marker M)).mulVec (Separated.speed ψ) i := by
  refine (h M n hn ψ x).trans (Finset.sum_congr rfl fun i _ => ?_)
  exact mul_comm _ _

/-- Thus the normalized shift is the actual derivative on every
stationary quotient, independently of the order of the quotient. -/
theorem directional (h : differentiates s a B) {M n : ℕ} (hn : n ≤ M)
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n) (x : Row v r) :
    euler n (ψ (read a.drift M (reading s a x))).val =
      ∑ i, (euler n ∘ position ψ) i *
        (ψ (read a.drift M (reading s a (direction s a B x i)))).val := by
  have ht := (Letter.Period.Mark.calibrated (direction s a B) (finite s a M)
    (B := B) (x := coordinate s a) (A := basis s a h M) (K := a.marker M)
    (coordinate_specialize s a M) (entry s a h M) (split s a h M)
    hn ψ (along s a h hn ψ)).2 x
  simp only [finite,arc_read] at ht
  exact ht.trans (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Insert
end
