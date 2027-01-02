module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Taylor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A fixed Taylor order and the strict margin on the constant term recover the stationary prediction bound without a per-leg stationary moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

theorem prediction {u : ι → Slot} (ha : PositiveScale l a)
    (h : Growth l a u) (hc : Meet.Graph.Control l a u) (hu : ∀ i, 1 ≤ (u i).cost) :
    ∀ᶠ i in l, |(u i).prediction| ≤ (u i).cost := by
  obtain ⟨m,hm⟩ := (hc.accuracy 1).exists
  have hs := IsLittleO.fun_sum (s := range m)
    (A := fun j i => |coeff (j+1) (u i).series| * |(√(a i))⁻¹| ^ (j+1))
    (fun j _ => h.positive j)
  filter_upwards [h.zero,hs.bound (by norm_num : (0:ℝ) < 1/4),hm,ha.pos,
    ha.zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with i hz he hm hp hl
  have ht := hu i
  rw [Real.norm_of_nonneg (zero_le_one.trans ht)] at he
  have hr : √(a i) ≤ 1 := by
    simpa using sqrt_le_sqrt (hl.trans (by norm_num : (1:ℝ)/4 ≤ 1))
  have hv := read_le_radius realNorm m ((one_le_inv₀ (sqrt_pos.mpr hp)).mpr hr) (u i).series
  simp only [radius_eq,sum_range_succ',realNorm_eq,pow_zero,mul_one] at hv
  rw [pow_one] at hm
  have h₀ : |(u i).prediction| ≤
      |(u i).prediction - read m (u i).series| + |read m (u i).series| :=
    (congrArg abs (sub_add_cancel _ _)).symm.le.trans (abs_add_le ..)
  linarith only [h₀,hv,hz,(le_abs_self _).trans he,hm,hl,ht]

variable (h : Program l a D t z L B K c H)

include h in
theorem Program.control (ha : PositiveScale l a) :
    Meet.Graph.Control l a (fun s => magnetic (t s) (z s) (2*B)) := by
  refine ⟨(h.growth ha).bounded,?_⟩
  intro R
  filter_upwards [h.bound ha (R+1)] with m hm
  filter_upwards [extra_power ha (isBigO_abs_left.mpr hm)] with s hs
  simp only [magnetic,WordJet.read,coeff_mk]
  rwa [abs_sub_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
