module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Ratio.Latitude

/-! A finite angular mesh in a rotation invariant source state.
The single-region quantities are excesses above the vacuum, so
the vacuum term occurs once throughout the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Band

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Geometry (angleWidth)
open UniqueCFT.Entropy
open Loop.Ratio (Measurement radius)


abbrev Point := ℝ × ℝ
abbrev Response := ℝ → Point → ℝ → ℝ

variable {S : Finset Sweep.Site → ℝ} {r : ℕ → ℝ} {I : Set ℝ}
    (a : Measurement S r I) (η : Point → ℝ) (U : ℝ → ℝ → ℝ) (τ : Response)

/-- The two caps and the change on the two long pieces of the ring. -/
def coarse (T : ℝ) (z : Point) : ℝ :=
  η z * (a.J (radius z) + U T (z.1-z.2) + U T (z.1+z.2)
    - 2 * (τ T z (12*angleWidth) - τ T z (4*angleWidth)))

/-- The four tubes at the ends of a positive length base. -/
def entry (T : ℝ) (n l : ℕ) (z : Point) : ℝ :=
  let h := arc n
  η z * (a.D (radius z) h h (((l:ℝ)-2)*h) + (τ T z (2*h) - τ T z h)
    - (τ T z (l*h) - τ T z ((l-1:ℕ)*h)))

/-- The weak first variation in the radius, with the derivative
on the smooth joint test. -/
def motion (T h : ℝ) (z : Point) : ℝ :=
  2 * π * η z * ((τ T z h - τ T z 0) / h) +
    (2 * sin z.1 * U T z.2) * fderiv ℝ η z (0,1)

variable {n : ℕ}

theorem entries (T : ℝ) (z : Point) (hn : 0 < n) :
    let h := arc n
    ∑ l ∈ Finset.Ioc (4*n) (12*n), entry a η τ T n l z =
      η z * ((∑ l ∈ Finset.Ioc (4*n) (12*n), a.D (radius z) h h (((l:ℝ)-2)*h)) +
        8 * n * (τ T z (2*h) - τ T z h) -
        (τ T z (12*angleWidth) - τ T z (4*angleWidth))) := by
  dsimp only [entry]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Nat.card_Ioc, show 12*n-4*n = 8*n by omega,
    nsmul_eq_mul, Nat.cast_mul,Nat.cast_ofNat, Lattice.telescope
      (fun j => τ T z (j*arc n)) _ _ (by omega),
    Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    mul_assoc (12:ℝ),mul_assoc (4:ℝ),Lattice.width hn]

private theorem change (T : ℝ) (z : Point) (hn : 0 < n) :
    2 * motion η U τ T (2*arc n) z - motion η U τ T (arc n) z =
      16 * n * η z * (τ T z (2 * arc n) - τ T z (arc n)) +
        (2 * sin z.1 * U T z.2) * fderiv ℝ η z (0,1) := by
  have h := Lattice.angle_pos hn
  have he : 16 * n * arc n = 2 * π := by
    rw [mul_assoc,Lattice.width hn,angleWidth]
    ring
  unfold motion
  rw [← he]
  field_simp
  ring

theorem identity (T : ℝ) (z : Point) (hn : 0 < n) :
    circle (coarse a η U τ) (entry a η τ) T n z =
      a.vacuum η n z + latitude η (U T) z -
        (2 * motion η U τ T (2*arc n) z - motion η U τ T (arc n) z) := by
  rw [circle, entries a η τ T z hn, coarse, change η U τ T z hn,
    Ratio.Measurement.vacuum,Ratio.Measurement.reading,latitude]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Band
end
