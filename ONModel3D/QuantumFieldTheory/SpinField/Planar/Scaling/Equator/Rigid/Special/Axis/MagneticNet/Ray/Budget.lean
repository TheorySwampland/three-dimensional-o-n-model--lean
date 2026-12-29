module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Budget
public import UniqueCFT.Entropy.Pulse.Short.Budget
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! The uniform rail price is a summable short budget at unit radius.
The strip comparison of the same ledger is the straight lower comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray

open Set Real MeasureTheory
open UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Pulse UniqueCFT.Geometry.Pulse.Short
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Time.Lower Loop.Time.Lower.Scale

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {K : Kinematics G} {D : CutData K.system}
    {Z z : ℝ} {φ : ℝ → ℝ}

private theorem constant_sum (C : ℝ) : Summable (fun j : ℕ => C / (2:ℝ)^j) := by
  simpa only [div_eq_mul_inv,inv_pow] using
    (summable_geometric_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left C

/-- A price which is independent of the width pays every local change below a fixed reference. -/
theorem short_budget (p : WindowData D) (v : Vacuum G.vacuum) (d : RailSchedule G.net G.vacuum 1)
    (hZ : 0 ≤ Z) (hb : ProbePrice G Z) :
    Short.Budget d v (fun _ => Pressure.Budget.weight * Z) where
  nonneg _ := mul_nonneg Pressure.Budget.weight_pos.le hZ
  large := constant_sum _
  small := constant_sum _
  bound := by
    intro L ρ s hρ hs _ i j b hij hjb hu hl
    let C := Pressure.Budget.weight * Z
    have hC : 0 ≤ C := mul_nonneg Pressure.Budget.weight_pos.le hZ
    have hp : 0 ≤ C/(s*ρ) := div_nonneg hC (mul_pos hs hρ).le
    have hd : Pressure.Budget.Rate G (2*1) ρ s (C/(s*ρ)) :=
      (p.plate v hZ hb hρ).rate D v hC d.tests
        fun F => Pressure.Budget.Comparison.compares (p.comparison v _) _ rfl rfl rfl F
    have hij' : i.val ≤ j.val := hij
    have hjb' : j.val ≤ b.val := hjb
    have hswap : j.val.swap.g-i.val.swap.g = i.val.k-j.val.k := by
      funext x
      simp only [Pi.sub_apply,Rails.swap_g,Layer.lower,sub_sub_sub_cancel_left]
    have h₁ := hd.upper p.unit hp (Rails.swap_mono hij') (Rails.swap_mono hjb') b.property.swap
      (Rails.swap_mono hjb') (by rw [hswap]; exact hl)
    change _ ≤ ENNReal.ofReal (C/(s*ρ) * ∫ x, (j.val.swap.g-i.val.swap.g) x) at h₁
    rw [hswap,← switched_price p.toPlatformData] at h₁
    have h₂ := hd.upper p.unit hp hij' hjb' b.property (hij'.trans hjb') hu
    have hg : 0 ≤ C/(s*ρ) * ∫ x, j.val.g x-i.val.g x :=
      mul_nonneg hp (integral_nonneg fun x => sub_nonneg.mpr (hij'.1 x))
    have hk : 0 ≤ C/(s*ρ) * ∫ x, i.val.k x-j.val.k x :=
      mul_nonneg hp (integral_nonneg fun x => sub_nonneg.mpr (hij'.2 x))
    simp only [Pi.sub_apply] at h₁
    have hc := add_le_add h₂ h₁
    rw [← ENNReal.ofReal_add hg hk] at hc
    rw [mul_add]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hc).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hg hk))

private theorem straight_pair {a L B : ℝ} (ha : a = 2) (i j : Rails.GuardedPair a L)
    (hg : i.val.g = fun _ => 0) (hk : i.val.k = fun _ => a) (hj : j ≤ i) :
    ∃ j₀ : Window.Pulse.Rail.Pair L, pair ha j₀ = j ∧
      pair ha (Window.Pulse.Rail.flat j₀.val.length) = i ∧
      j₀ ≤ Window.Pulse.Rail.flat j₀.val.length ∧
      ∀ x, a + B ≤ j.val.k x → 2 + B ≤ j₀.val.k x := by
  subst a
  have hi : Window.Pulse.Rail.flat j.val.length = i := by
    refine Subtype.ext (Layer.eq_of_profiles hg.symm ?_)
    funext x
    change 2 - 2 = 2 - i.val.k x
    rw [hk]
  exact ⟨j,rfl,hi,hj.trans_eq hi.symm,fun _ h => h⟩

/-- The ledger and the unnormalized rail family use the same straight comparison. -/
theorem short_line {N : Net H} {Ω : H} {d : RailSchedule N Ω 1} {v : Vacuum Ω}
    (hq : Quote d v φ) (h : (ledger d v hq).Line z) : Short.Line d v z := by
  intro ε hε
  obtain ⟨A,B,L₀,hA,hB,hL⟩ := h ε hε
  refine ⟨A,B,L₀,hA,hB,fun L hl i j hg hk hji hx => ?_⟩
  obtain ⟨j₀,hj,hi,hle,hw⟩ := straight_pair (B := B) (mul_one 2) i j hg hk hji
  have hc := hL L hl j₀ hle fun x h₁ h₂ => hw x (hx x h₁ h₂)
  change _ ≤ ((d.windows L).family v).cost (pair (mul_one 2) j₀)
    (pair (mul_one 2) (Window.Pulse.Rail.flat j₀.val.length)) at hc
  rwa [hi,hj] at hc

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Ray
