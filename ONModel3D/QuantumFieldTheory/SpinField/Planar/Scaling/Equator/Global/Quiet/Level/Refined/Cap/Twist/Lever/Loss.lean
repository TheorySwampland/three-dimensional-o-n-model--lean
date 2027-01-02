module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Lever.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the magnetic exponent only to the desired test.
The approximation error, which may live in every sector, uses
the ordinary contraction bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Cap.Filtered (real)
open scoped InnerProductSpace ComplexConjugate Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x y z w : H} {K : Submodule ℂ H} {U : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {hi : D ≤ B} {a c : ℝ}

local notation "J" => modularConjugation (standard u v)
local notation "L" => Nest.restrict hi r t u v
local notation "C" => Scalar.center Ω U

open Metric Set
variable {M : Set ℂ → VonNeumannAlgebra H} {p : ℂ} {q s l : ℝ}

theorem perturb (hΩ : ‖Ω‖ = 1) (hb : conjugate U B = B) (hd : conjugate U D = D)
    (hf : U Ω = Ω) (hi : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (x z : H) :
    ‖Nest.restrict hi r t u v (C x)‖ ≤ ‖Nest.restrict hi r t u v (C z)‖ +
      2*‖x - real (modularConjugation (standard u v)) z‖ := by
  let y := real (modularConjugation (standard u v)) z
  have hm := norm_sub_norm_le (Nest.restrict hi r t u v (C x))
    (Nest.restrict hi r t u v (C y))
  rw [← map_sub,← map_sub] at hm
  have he := hm.trans ((Nest.contract ..).trans (center_bound hΩ U (x-y)))
  exact (sub_le_iff_le_add'.mp he).trans (add_le_add (real_bound hb hd hf hi r t u v _) le_rfl)

theorem gain [K.HasOrthogonalProjection] (f : Reservoir.Charts M Ω U K q)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hb : conjugate U B = B)
    (hk : Nest.Reduces u v K) (hl : 0 < l) (h : M (ball p l) ≤ B)
    (hs : 0 < s) (hw : 100*s ≤ l) (hi : M (ball p (100*s)) ≤ B)
    (r : Cyclic (M (ball p (100*s))) Ω) (t : Cyclic (M (ball p (100*s))).commutant Ω)
    (hz : z ∈ K) (x : H) :
    ‖Nest.restrict hi r t u v (C x)‖ ≤ 2*‖z‖ * ((100/l)*s)^q +
      2*‖x - real (modularConjugation (standard u v)) z‖ := by
  have ht : 100/l*s ∈ Ioc (0:ℝ) 1 := by
    rw [div_mul_eq_mul_div]
    exact ⟨by positivity,(div_le_one hl).mpr hw⟩
  have he : 100/l*s*l = 100*s := by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hl.ne']
  have hh : ∀ (D : VonNeumannAlgebra H), D = M (ball p (100/l*s*l)) →
      ∀ (hj : D ≤ B) (r : Cyclic D Ω) (t : Cyclic D.commutant Ω),
        ‖Nest.restrict hj r t u v (C z)‖ ≤ ‖C z‖ * (100/l*s)^q := by
    rintro _ rfl hj r t
    exact Nest.local_gain f hk hl ht h hj r t hb hz
  exact (perturb f.vacuum hb (f.motion _) f.fixed hi r t u v x z).trans
    (add_le_add ((hh _ (by rw [he]) hi r t).trans (mul_le_mul_of_nonneg_right
      (center_bound f.vacuum U z) (Real.rpow_nonneg ht.1.le _))) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Lever
end
