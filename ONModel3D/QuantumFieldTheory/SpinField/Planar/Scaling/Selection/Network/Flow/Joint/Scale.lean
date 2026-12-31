module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Package
import Mathlib.Tactic.Ring

/-! Change the width interval of a response to the unit interval
before taking the directional derivatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response

variable {Ω G : Type} [MeasurableSpace Ω] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : Ω → ℝ} {hc : ∀ ω, 0 ≤ c ω} {hm : Measurable c}
    {o : ℝ → Table.Map Ω} {b ρ K : ℝ}

theorem scaled {u v : ℝ} (hb : 0 < b) (huv : u ≤ v) :
    Table.relax (fun t => b * c t) (fun t => mul_nonneg hb.le (hc t)) (hm.const_mul b) u v =
      Table.relax c hc hm (b*u) (b*v) := by
  ext x t
  rw [Table.relax_apply_of_le _ _ _ huv,Table.relax_apply_of_le _ _ _
    (mul_le_mul_of_nonneg_left huv hb.le)]
  congr 2
  ring

def rescale (R : Response G c hc hm o 0 b ρ K) (hb : 0 < b) :
    Response G (fun t => b * c t) (fun t => mul_nonneg hb.le (hc t)) (hm.const_mul b)
      (fun u => o (b*u)) 0 1 ρ (K/b) where
  map u v := R.map (b*u) (b*v)
  radius := R.radius
  reference u v hu huv hv := by
    rw [scaled hb huv]
    exact R.reference _ _ (mul_nonneg hb.le hu) (mul_le_mul_of_nonneg_left huv hb.le)
      (mul_le_of_le_one_right hb.le hv)
  bound u v hu huv hv := by
    rw [div_div,mul_sub]
    exact R.bound _ _ (mul_nonneg hb.le hu) (mul_lt_mul_of_pos_left huv hb)
      (mul_le_of_le_one_right hb.le hv)
  restrict u u' v v' hu huu hu' huv hvv hv' x hx := by
    rw [scaled hb hvv,scaled hb huu]
    exact R.restrict _ _ _ _ (mul_nonneg hb.le hu) (mul_le_mul_of_nonneg_left huu hb.le)
      (mul_lt_mul_of_pos_left hu' hb) (mul_lt_mul_of_pos_left huv hb)
      (mul_le_mul_of_nonneg_left hvv hb.le) (mul_le_of_le_one_right hb.le hv') x hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Response
end
