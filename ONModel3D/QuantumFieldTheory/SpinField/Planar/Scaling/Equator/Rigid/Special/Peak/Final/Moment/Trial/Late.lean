module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trial.Early
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Apply the real outer estimate to both fields before differentiating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian Stress.Fixed
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile.Insertion (Frame CompactSource)
open Source.Expansion (affine vary)
open Source.Lattice (Window)
open Source.Insertion (cov drift driveTest coefficient)

variable {F : Frame} {w : Window} {f g k ω b W : Point 2 → ℝ} {x : Point 2}
    {J : Site → ℝ} {i : Fin 3} {a t u v : ℝ}

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
variable {C D p K L ε : ℝ}

open Equator.Quiet.Profile.Insertion (PositiveSource)
open Source.Expansion (Schedule Line)

namespace Trial

variable {B H M b l q r X p' : ℝ} {S : Schedule F.ν B} {z : Site}

open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile.Insertion.Frame.Shell (δ)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {R : ℝ}


variable {c : Point 2} {U η : ℝ}

def Tails (F : Frame) (w : Window) (a : ℝ) (f ω g : Point 2 → ℝ) (J : Site → ℝ)
    (i : Fin 3) (U D η : ℝ) :=
  ∀ R ≥ U, ∀ t ∈ Icc (0:ℝ) 1, |reading F w a (affine f g t) ω (Trim.late F R J) i| ≤
    D*R^(-η)

theorem bound_late (hs : Tails F w a f ω g J i U D η)
    (hm : Series (4*K) (partition F f g)) (hr : U ≤ R) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    |Trim.total F w (Trim.late F R J) i (Trim.curve F w a f ω g) t| ≤
      16*K*D*R^(-η) := by
  have ht' := hs R hr (t/2) ⟨div_nonneg ht.1 zero_le_two,by linarith only [ht.2]⟩
  have h0 := hs R hr 0 ⟨le_rfl,zero_le_one⟩
  rw [affine,zero_smul,add_zero] at h0
  have hu := (abs_sub ..).trans (add_le_add ht' h0)
  rw [← Trim.formula,weighted,change,abs_mul]
  exact (mul_le_mul hu (series_bound hm ht) (abs_nonneg _)
    ((abs_nonneg _).trans hu)).trans_eq (by ring)

theorem normalized_tail {α : ℝ} (ha : 0 < a)
    (h : ∀ R ≥ U, ∀ t ∈ Icc (0:ℝ) 1, ∀ I : Site → ℝ, (∀ z, |I z| ≤ 1) →
      (∀ z, I z ≠ 0 → R ≤ ‖F.position z‖) →
      |∑ z ∈ box (F.extent w.L), I z * coefficient F w.a w.L i z *
        F.pair w.u w.v z (affine f g t) ω| ≤ D*a^2*R^(-α))

    (hj : ∀ z, |J z| ≤ 1) : Tails F w a f ω g J i U D α := by
  intro R hr t ht
  have he (z) : |Trim.late F R J z| ≤ 1 := by
    unfold Trim.late
    split
    · exact hj z
    simp
  have hh (z) (hz : Trim.late F R J z ≠ 0) : R ≤ ‖F.position z‖ := by
    unfold Trim.late at hz
    split at hz
    · exact le_of_lt (by assumption)
    contradiction
  simp only [reading,← mul_div_assoc,← Finset.sum_div]
  rw [abs_div,abs_of_nonneg (sq_nonneg a),div_le_iff₀ (by positivity)]
  exact (h R hr t ht _ he hh).trans_eq (by ring)

end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
