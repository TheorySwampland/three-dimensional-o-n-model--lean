module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Moving

/-! Sample coordinate changes, powers and period increments as
matrices on the same finite jet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc

open Letter.Period Letter.Period.Magnetic.Germ
open Change (array array_apply array_read sampled_power)
open Filter
open scoped Matrix Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)

local notation "V" => ι → ℝ
local notation "E" => (ι → ℝ) →L[ℝ] ι → ℝ

theorem compose {A B : (V) → E} (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0) :
    array Z M (fun z => (A z).comp (B z)) = array Z M A * array Z M B := by
  ext i j
  rw [array_read]
  have hy := analytic_apply hb (analyticAt_const (v := Pi.single j (1:ℝ)))
  have he := congrFun (array_apply Z M ha hy) i
  refine he.trans ?_
  change (∑ k, array Z M A i k * sample Z M (fun z => B z (Pi.single j 1) k)) = _
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (array_read Z M B k j).symm

theorem powers {A : (V) → E} (ha : AnalyticAt ℝ A 0) (n : ℕ) :
    array Z M (fun z => A z ^ n) = array Z M A ^ n := by
  ext i j
  rw [array_read]
  have h := sampled_power Z M ha n j
  exact congrFun (h.trans (Matrix.mulVec_single_one (array Z M A ^ n) j)) i

theorem identity : array Z M (fun _ => (1 : E)) = 1 := by
  have h := powers Z M (A := fun _ => (1 : E)) analyticAt_const 0
  simpa only [pow_zero] using h

theorem agree {A B : (V) → E} (h : A =ᶠ[𝓝 0] B) :
    array Z M A = array Z M B := by
  ext i j
  rw [array_read,array_read]
  apply Slot.Grid.congr
  filter_upwards [h] with z hz
  rw [hz]

theorem plus {A B : (V) → E} (ha : AnalyticAt ℝ A 0) (hb : AnalyticAt ℝ B 0) :
    array Z M (fun z => A z + B z) = array Z M A + array Z M B := by
  ext i j
  rw [Matrix.add_apply,array_read,array_read Z M A,array_read Z M B]
  let f (T : (V) → E) (z : V) := T z (Pi.single j 1) i
  have hx {T : (V) → E} (h : AnalyticAt ℝ T 0) : AnalyticAt ℝ (f T) 0 :=
    Slot.Grid.index_analytic (analytic_apply h (analyticAt_const (v := Pi.single j (1:ℝ)))) i
  change sample Z M (fun z => f A z + f B z) = sample Z M (f A) + sample Z M (f B)
  rw [sample,sample,sample,formal_add (hx ha) (hx hb),map_add,map_add]

theorem increment {A : (V) → E} (ha : AnalyticAt ℝ A 0) (n : ℕ) :
    array Z M (fun z => (1 + A z)^n - 1) = (1 + array Z M A)^n - 1 := by
  have h₁ : AnalyticAt ℝ (fun z => (1:E) + A z) 0 := analyticAt_const.add ha
  have h₂ : AnalyticAt ℝ (fun z => ((1:E) + A z)^n - 1) 0 :=
    (h₁.pow n).sub analyticAt_const
  rw [eq_sub_iff_add_eq,← identity Z M,← plus Z M h₂ (analyticAt_const (v := (1:E)))]
  simp only [sub_add_cancel]
  rw [powers Z M h₁,plus Z M (analyticAt_const (v := (1:E))) ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Arc
