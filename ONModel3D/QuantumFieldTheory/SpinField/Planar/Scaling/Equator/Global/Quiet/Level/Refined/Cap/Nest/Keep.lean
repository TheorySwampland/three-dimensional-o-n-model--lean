module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Strip
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The restricted reading belongs to any modular invariant
closed sector containing the unturned coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

open Cap.Twist (orbit)
open Filter
local notation "S₀" => standard r t

theorem Bridge.zero (h : Bridge r t z a) (hx : ∀ s, Twist.orbit S₀ a x s = 0) :
    ⟪z,x⟫_ℂ = 0 := by
  have h₁ := (approximation (S := S₀) z (show Tendsto (fun _ : ℕ => x) atTop (𝓝 x) from tendsto_const_nhds)).moderate
  have he : ∀ᶠ n in atTop, Twist.test (Twist.orbit S₀ z x) n 0 = 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have ht := h.shift x hn (-(((π/2:ℝ):ℂ)*Complex.I))
    rw [neg_add_cancel,show Twist.orbit S₀ a x = fun _ => 0 from funext hx] at ht
    simpa only [Twist.test,mul_zero,MeasureTheory.integral_zero] using ht.symm
  have hz := tendsto_nhds_unique_of_eventuallyEq (Twist.approximate h₁ 0)
    (tendsto_const_nhds (x := (0:ℂ))) (by simpa only [Filter.EventuallyEq,Complex.ofReal_zero] using he)
  rw [smul_eq_zero,Twist.orbit,motion_zero] at hz
  exact hz.resolve_left (Real.sqrt_pos.mpr Real.pi_pos).ne'

def Reduces (r : Cyclic D Ω) (t : Cyclic D.commutant Ω) (K : Submodule ℂ H) : Prop :=
  ∀ s : ℝ, ∀ x ∈ K, unitary (standard r t) s x ∈ K

theorem Bridge.keep [K.HasOrthogonalProjection] (h : Bridge r t z a)
    (hk : Reduces r t K) (ha : a ∈ K) : z ∈ K := by
  let b := z - K.starProjection z
  have hb : ∀ y ∈ K, ⟪y,b⟫_ℂ = 0 := K.sub_starProjection_mem_orthogonal z
  have he : ⟪z,b⟫_ℂ = 0 := by
    apply h.zero
    intro s
    have hh := hb _ (hk (-s) a ha)
    rw [← (unitary S₀ s).inner_map_map] at hh
    change ⟪motion S₀ s (motion S₀ (-s) a),motion S₀ s b⟫_ℂ = _ at hh
    rwa [← motion_add,add_neg_cancel,motion_zero] at hh
  have hz : ⟪b,b⟫_ℂ = 0 :=
    (inner_sub_left ..).trans (by rw [he,hb _ (K.starProjection_apply_mem z),sub_zero])
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp (inner_self_eq_zero.mp hz)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
