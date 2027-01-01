module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Rated
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the joint marginal of the last report and the exterior reading at every retained degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay

open Finset PowerSeries WordJet TreeJet
open Network Critical NonGaussian MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical

variable {A κ : Type} [Fintype A] [Fintype κ]
    {V : Finset Site} {S : System (↥V → A) κ}
    {d : Fee κ} {i j m n : ℕ} {z : ℝ}
    {X O : (↥V → A) → Direction}

attribute [local instance] Panel.finite

variable {P : Panel (↥V → A)} {l : ℕ} {H K H' K' δ : ℝ} {f : P.I → Direction}

variable {J : Type} [Fintype J] {T : Kernel (↥V → A) J} {g : J → Direction}

theorem Rated.reported (hT : Located T P.regionᶜ) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (hg : ∀ j, testNorm d.k d.r (g j) ≤ H)
    (ha : S.law.Faithful (T.join P.kernel) d.k d.r δ d.η) (hd : 0 ≤ δ)
    (hp : ∀ f, S.law.fare P.kernel d.k d.r f ≤ K*P.charge.mass d.k d.r f) :
    Rated S d P (report T g) d.k ((1+δ)*(H*K)) H := by
  refine ⟨le_rfl,by positivity,hT.guard g hh hg,?_⟩
  intro f m hm hf
  have hb := d.scale
  have he := d.small
  have hw := ha.bound (fun b => g b.1*f b.2) (show 0 ≤ H*d.B^m by positivity)
    fun b => (map_mul_le_mul ..).trans (mul_le_mul (hg _) (hf _) (apply_nonneg ..) hh)
  rw [report_mul]
  refine hw.trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left ((joint_fare T P.kernel f g hg).trans
      (mul_le_mul_of_nonneg_left (hp f) hh)) (by positivity : 0 ≤ 1+δ)).trans_eq (by ring)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb hm) he).trans d.errors.reading) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay
end
