module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Distant.Source.Control
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extract the shifted radial decay of the physical field. A local
perturbation is allowed at full size inside its active region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {w : Window}
    {A B L ρ K M a δ ε t : ℝ} {x y c : Point 2} {f g ω : Point 2 → ℝ}
    {G : Primitive.Control}

variable {H M' d m r b k σ : ℝ} {z : Site}

def price (K : ℝ) := 11*K*Chart.plain K

theorem price_pos (hk : 1 ≤ K) : 0 < price K := by
  have hp := Chart.plain_pos hk
  have h₀ := zero_lt_one.trans_le hk
  unfold price
  positivity

variable (h : Optics.Constants F.ν K) (e : Shape 1 ρ L c ω) (hr : Range 1 ρ L c x m)
    (hw : 1 ≤ w.f)
include h e hr hw

theorem base (y : Point 2) :
    At (F.source (cut w.f) ω) y (price K * Chart.tail L c y) := by
  have ht := (Chart.tail_mem hr.size c y).1
  have ha : Chart.amplitude K ρ ≤ Chart.plain K := Chart.amplitude_le hr.unit
  have hp := h.price.1
  have hk : 1 ≤ 11*K := by linarith only [hp]
  refine ⟨(le_abs_self _).trans ((Chart.source h e hr w y).trans
    (mul_le_mul_of_nonneg_right (ha.trans
      (le_mul_of_one_le_left (Chart.plain_pos hp).le hk)) ht.le)),?_⟩
  intro v hv
  unfold price
  rw [mul_assoc (11*K)]
  exact (Chart.local_price h e hr hw hv).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right ha ht.le) (zero_le_one.trans hk)) (rpow_nonneg dist_nonneg _))

theorem positive (hB : Chart.plain K+1 ≤ B) (hg : Wide L c x g) (hn : 0 ≤ g)
    (ht : t ∈ Icc (0:ℝ) 1) : PositiveSource (F.source (cut w.f) ω + t • g) B := by
  have hf := Chart.positive h e hr hw
  have hc : Continuous g := regular_continuous (K := 1) fun y z _ => by
    rw [one_mul]; exact hg.smooth _ _
  have hi : Integrable g := hc.integrable_of_hasCompactSupport hg.compact
  refine ⟨⟨hf.integrable.add (hi.smul t),hf.compact.add
    (hg.compact.smul_left (f := fun _ => t))⟩,fun y => ?_⟩
  exact ⟨add_nonneg (hf.nonneg y) (mul_nonneg ht.1 (hn y)),
    (add_le_add (hf.range y).2 ((mul_le_of_le_one_left (hn y) ht.2).trans
      ((le_abs_self _).trans (hg.bounded y)))).trans hB⟩

theorem uniform (hg : Wide L c x g) (hn : 0 ≤ g) (ht : t ∈ Icc (0:ℝ) 1) (y : Point 2) :
    At (F.source (cut w.f) ω + t • g) y (price K + 1) := by
  have hf := (base h e hr hw y).mono
    (mul_le_of_le_one_right (price_pos h.price.1).le (Chart.tail_mem hr.size c y).2)
  exact hf.perturb ⟨(le_abs_self _).trans (hg.bounded y),
    fun v _ => by rw [one_mul]; exact hg.smooth _ _⟩ hn ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Field
end
