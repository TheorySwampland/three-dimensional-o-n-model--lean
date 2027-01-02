module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Program
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Only the moving leg estimates enter coefficient growth. Freezing the endpoint leaves every coefficient and every size moment unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

variable (h : Program l a D t z L B K c H)

include h in
theorem Program.growth (ha : PositiveScale l a) :
    Growth l a (fun s => magnetic (t s) (z s) (2*B)) := by
  apply Meet.Graph.growth ha
  · filter_upwards [h.actual] with s hs
    simp only [magnetic,coeff_mk]
    have ht : |(t s).term 0| ≤ (2*(2*B))^((t s).legs.card+1) :=
      Meet.Graph.zero_bound (t := (t s).actual) hs
    exact ht.trans_eq (by ring)
  intro j
  let d := j+1
  filter_upwards [ha.pos,ha.zero.eventually_le_const zero_lt_one,h.actual,h.moment d (4*d)]
    with s hp hu hs hm
  have hr := sqrt_pos.mpr hp
  have hr' : √(a s) ≤ 1 := by simpa using sqrt_le_sqrt hu
  have ht : (t s).moment d (√(a s))⁻¹ (4*d) ≤ (√(a s))⁻¹ ^ 2 := by
    rwa [inv_pow,sq_sqrt hp.le,← one_div (a s),le_div_iff₀ hp]
  have hb : ((√(a s))⁻¹ ^ 2) ^ d * |(t s).term d| ≤
      √((√(a s))⁻¹) * (2*(2*B)) ^ ((t s).legs.card+1) :=
    Meet.Graph.term_bound (t := (t s).actual) (d := d) hs ((one_le_inv₀ hr).mpr hr') ht
  rw [inv_pow,sq_sqrt hp.le,inv_pow,sqrt_inv,inv_mul_le_iff₀ (pow_pos hp _),
    mul_left_comm,le_inv_mul_iff₀ (sqrt_pos.mpr hr)] at hb
  simp only [magnetic,coeff_mk]
  rw [mul_comm _ (√(√(a s)))]
  apply hb.trans
  have hh := zero_le_one.trans h.one
  exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 2))
    (pow_nonneg hp.le d))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
