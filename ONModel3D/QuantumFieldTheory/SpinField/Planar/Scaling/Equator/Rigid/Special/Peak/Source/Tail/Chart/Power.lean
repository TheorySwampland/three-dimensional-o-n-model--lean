module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Passage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Only the logarithmic derivative on active angular patches
and in the outer spatial cutoff is needed at infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut cut_mem cut_zero)
open Critical Motion
open scoped Topology

open Diagonal (active_radius duration time_inside)

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h d C H R T : ℝ} {x y : Point 2}

def PowerTail (u : Ultrafilter ℕ) (F : ℕ → Frame) (w : ℕ → Window)
    (a τ σ : ℕ → ℝ) (n h : ℝ) : Prop :=
  ∃ δ > (0:ℝ), ∃ C > (0:ℝ), ∃ R₀ ≥ (1:ℝ), ∀ᶠ i in u,
    ∀ v ∈ Icc (0:ℝ) 1, ∀ x, Cap.window n (atPoint (σ i) x) ≠ 0 →
      ∀ z, R₀ ≤ ‖(F i).position z‖ → ‖(F i).position z‖ ≤ 4*(w i).L →
        |drive (F i) (w i) (τ i) (σ i) h x v z / (a i)^2| ≤
          C*‖(F i).position z‖^(-4-δ)

theorem Varying.bounded_on {X : Type*} [MetricSpace X] {K : Set X}
    {f : ℕ → X → ℝ} {g : X → ℝ} (h : Varying u K f g)
    (hu : (u : Filter ℕ) ≤ atTop) (hk : IsCompact K) :
    ∃ B > (0:ℝ), ∀ᶠ i in u, ∀ x ∈ K, |f i x| ≤ B := by
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (h.continuous hu)
  refine ⟨|B|+1,by positivity,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h.uniform hu hk) 1 one_pos] with i hi x hx
  have he := (hi x hx).le
  rw [Real.dist_eq] at he
  have hf := hB x hx
  rw [Real.norm_eq_abs] at hf
  have hz := abs_sub_abs_le_abs_sub (f i x) (g x)
  rw [abs_sub_comm (f i x)] at hz
  linarith only [hz,hf,he,le_abs_self B]

theorem active_chart (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (H : WindowBound n) :
    ∃ R > (0:ℝ), ∀ᶠ i in u, ∀ x, Cap.window n (atPoint (σ i) x) ≠ 0 → ‖x‖ ≤ R := by
  have hq := half_pos (Real.sqrt_pos.mpr hp)
  have hr := zero_lt_one.trans_le H.radius_one
  refine ⟨H.R/(√s/2),by positivity,?_⟩
  filter_upwards [hs.sqrt.eventually_const_lt (half_lt_self (Real.sqrt_pos.mpr hp))]
    with i hi x hx
  have he := (active_radius H hx).2
  rw [atPoint,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg (Real.sqrt_nonneg _)] at he
  rw [le_div_iff₀ hq,mul_comm]
  exact (mul_le_mul_of_nonneg_right hi.le (norm_nonneg _)).trans he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
