module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Single.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Reading.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use a short real interval where a high order interpolation cancels the aperture losses. Its length may depend on the requested small exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (CompactSource PositiveSource Pricing Rate)
open Price (Paid Hole)
open Source.Expansion (Schedule affine Series)
open scoped Classical

variable {F : Frame} {B C D K M H L U X₀ A a u v d q b r l γ t ε : ℝ}
    {f g ω : Point 2 → ℝ} {x y : Point 2} {z : Site} {P : Pricing F.ν B}
    {Y X : Observable} {I : Finset Site}



def Transfer (a M L : ℝ) :=
  ∀ {X : ℝ → ℝ} {D : ℝ}, a ≤ D → Series M X →
    (∀ t ∈ Icc (0:ℝ) (1/2), |X t| ≤ D) →
    ∀ t ∈ Icc (0:ℝ) (1/4), |X t-X 0| ≤ L*D*t

theorem transfer (hγ : 0 < γ) (K : ℝ) :
    ∀ᶠ d : ℝ in atTop, ∀ a ≥ exp (-d), Transfer a (exp (K*d)) (exp (3*γ*d)) := by
  obtain ⟨j,hj⟩ := exists_nat_gt ((K+1)/γ)
  have hp : K+1 ≤ γ*((j+2:ℕ):ℝ) := by
    push_cast
    linarith only [(div_lt_iff₀ hγ).mp hj,hγ]
  obtain ⟨A,hA,ha⟩ := Source.Tail.forward (show 2 ≤ j+2 by omega)
  have ht := tendsto_id.const_mul_atTop hγ
  filter_upwards [eventually_ge_atTop (0:ℝ),
    (tendsto_exp_atTop.comp ht).eventually_ge_atTop A,
    (tendsto_exp_neg_atTop_nhds_zero.comp ht).eventually_le_const
      (by norm_num : (0:ℝ) < 1/2)] with d hd hA' hh a he X D hD hx hb t ht'
  have hv := (exp_pos _).trans_le (he.trans hD)
  have hi : exp (K*d)*exp (-(γ*d))^(j+2) ≤ D := by
    refine le_trans ?_ (he.trans hD)
    rw [← exp_natCast_mul,← exp_add,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hp hd]
  have hw := ha ⟨exp_pos _,hh⟩ hv.le le_rfl hi hv.le hx
    (Y := X) (fun r hr => ⟨by rw [sub_self,abs_zero],hb r hr⟩) t ht'
  rw [mul_zero,add_zero] at hw
  change _ ≤ A*D/exp (-(γ*d))^2*t at hw
  have hu : A ≤ exp (γ*d) := hA'
  refine hw.trans (mul_le_mul_of_nonneg_right ?_ ht'.1)
  rw [div_le_iff₀ (by positivity : 0 < exp (-(γ*d))^2),mul_right_comm (exp _) D,
    ← exp_natCast_mul,← exp_add,show 3*γ*d+(2:ℕ) * -(γ*d) = γ*d by push_cast; ring]
  exact mul_le_mul_of_nonneg_right hu hv.le

theorem series_zero {f : ℝ → ℝ} (h : Series M f) (ht : t ∈ Icc (0:ℝ) (1/2)) :
    |f t - f 0| ≤ 4*M*t := by
  have hp := h.nonneg
  have he := h.taylor
  have hu := he.2.2 t (by rw [abs_of_nonneg ht.1]; exact ht.2)
  have hi := (abs_sub_abs_le_abs_sub (f t-f 0) (deriv f 0*t)).trans hu
  rw [abs_mul,abs_of_nonneg ht.1] at hi
  have hv : 2*M*t^2 ≤ 2*M*t :=
    mul_le_mul_of_nonneg_left (by nlinarith only [ht.1,ht.2]) (by positivity)
  linarith only [hi,hv,mul_le_mul_of_nonneg_right he.2.1 ht.1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Single
end
