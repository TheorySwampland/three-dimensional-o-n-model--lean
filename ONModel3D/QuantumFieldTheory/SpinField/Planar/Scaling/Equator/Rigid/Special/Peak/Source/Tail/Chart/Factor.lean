module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Power
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform price of the moving angular factor in a fixed chart.
Its dependence on the remote site is linear. -/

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

def angularFactor (t s n : ℝ) (p : Coordinates) :=
  outer t s n p.1.2 p.1.1 * (2*(b t s p.1.2 ⬝ᵥ p.2))

theorem angular_bound (hu : (u : Filter ℕ) ≤ atTop) (ht : Tendsto τ u (𝓝 t))
    (hs : Tendsto σ u (𝓝 s)) (hp : 0 < s) (n R : ℝ) :
    ∃ B > (0:ℝ), ∀ᶠ i in u, ∀ v ∈ Icc (0:ℝ) 1, ∀ x : Point 2, ‖x‖ ≤ R →
      ∀ y : Point 2, 0 < ‖y‖ →
        |angularFactor (τ i) (σ i) n ((v,x),y)| ≤ B*‖y‖ := by
  let K := (Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:Point 2) R) ×ˢ Metric.closedBall (0:Point 2) 1
  have hk : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall ..)).prod (isCompact_closedBall ..)
  have hf : Varying u K (fun i => angularFactor (τ i) (σ i) n) (angularFactor t s n) := by
    rintro ⟨⟨v,x⟩,y⟩ ⟨⟨hv,_⟩,_⟩ q hq
    have he := (tendsto_nhdsWithin_iff.mp hq).1
    have hx := he.fst_nhds.snd_nhds
    exact (outer_limit ht hs hx he.fst_nhds.fst_nhds hp hv.1 n).mul
      ((vector_limit ht hs hx he.snd_nhds hp).const_mul 2)
  obtain ⟨B,hB,h⟩ := hf.bounded_on hu hk
  refine ⟨B,hB,?_⟩
  filter_upwards [h] with i hi v hv x hx y hy
  have hy' : ‖y‖⁻¹ • y ∈ Metric.closedBall (0:Point 2) 1 := by
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hy),inv_mul_cancel₀ hy.ne']
  have he := hi ((v,x),‖y‖⁻¹ • y) ⟨⟨hv,by rwa [Metric.mem_closedBall,dist_zero_right]⟩,hy'⟩
  have hf' : angularFactor (τ i) (σ i) n ((v,x),‖y‖⁻¹ • y) =
      angularFactor (τ i) (σ i) n ((v,x),y) / ‖y‖ := by
    simp only [angularFactor,dotProduct_smul,smul_eq_mul]
    ring
  rwa [hf',abs_div,abs_of_pos hy,div_le_iff₀ hy] at he

theorem body_abs_le (G : Frame) (W : Window) (A t s ε n h v : ℝ) (x y : Point 2) :
    let z := siteAt G y
    |body G W A t s ε n h ((v,x),y)| ≤
      |angularFactor t s n ((v,x),G.position z)| * |drive G W t s h x v z / A^2| := by
  intro z
  let q := cut W.L (G.position z) * (1-cut W.a (G.position z)) *
    movingGate s ε (lengthLog t s x v) (G.position z)
  have h₁ := cut_mem W.L (G.position z)
  have h₂ := cut_mem W.a (G.position z)
  have h₃ : movingGate s ε (lengthLog t s x v) (G.position z) ∈ Icc (0:ℝ) 1 :=
    ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩
  have h₄ : q ∈ Icc (0:ℝ) 1 := by
    have he := sub_nonneg.mpr h₂.2
    refine ⟨mul_nonneg (mul_nonneg h₁.1 he) h₃.1,?_⟩
    exact (mul_le_of_le_one_right (mul_nonneg h₁.1 he) h₃.2).trans
      ((mul_le_of_le_one_right h₁.1 (sub_le_self _ h₂.1)).trans h₁.2)
  have eq : body G W A t s ε n h ((v,x),y) = q *
      (angularFactor t s n ((v,x),G.position z) * (drive G W t s h x v z / A^2)) := by
    simp only [body,entry,coefficient,angularFactor,q,z]
    ring
  rw [eq,abs_mul,abs_of_nonneg h₄.1,abs_mul]
  exact mul_le_of_le_one_left (by positivity) h₄.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
