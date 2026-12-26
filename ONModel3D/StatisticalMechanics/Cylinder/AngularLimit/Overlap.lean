module

public import ONModel3D.StatisticalMechanics.Cylinder.AngularLimit.Definition
import Mathlib.Tactic

/-! Translations preserve the observed direction. The rotated trial kernel sees exactly the first column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit

open Direction MeasureTheory Filter
open Cylinder.Frame (normal)
open scoped Topology ENNReal InnerProductSpace

variable {N L : ℕ+} {β ρ μ ε : ℝ} {R : ℕ}

open Cylinder.Frame (act act_mul act_north act_one normal_translate normal_turn)

theorem V_act (t : ℝ) (g : GroupO N) (e x : Spin N) :
    Laplace.V t (act g e) (act g x) = Laplace.V t e x := by
  rw [Laplace.V, Laplace.V, Laplace.angular_act]

theorem V_combined (ρ : ℝ) (R : ℕ) (g : GroupO N) (y : Square L)
    {s v : Layer N L} (hs : normal s = north N) (hv : layerMean v ≠ 0) :
    V N L ρ R (s, Copy.combined g y v) =
      Laplace.V (Laplace.kappa ρ R L) (column g) (normal v) := by
  rw [V, hs, Copy.combined_apply, normal_translate, normal_turn _ hv,
    ← V_act _ g (north N), act_north, ← act_mul, mul_inv_cancel, act_one]

theorem overlap (hN : 2 ≤ N.val) (β ρ : ℝ) (R : ℕ) (g : GroupO N) (y : Square L) :
    (∫ z, V N L ρ R z * V N L ρ R (z.1, Copy.combined g y z.2)
      ∂Facing.reference N L β) =
      Laplace.overlap (Laplace.kappa ρ R L) (north N) (column g) := by
  let t := Laplace.kappa ρ R L
  let f := fun x => Laplace.V t (north N) x * Laplace.V t (column g) x
  have hc : Continuous f :=
    (Laplace.continuous_V _ _).mul (Laplace.continuous_V _ _)
  refine Eq.trans ?_ (integral_snd hN L β f hc)
  apply integral_congr_ae
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Facing.ae_normal N L β),
    Measure.quasiMeasurePreserving_snd.ae (mean_ne_zero hN L β)] with z hs hv
  simp only [V_combined ρ R g y hs hv]
  simp only [V, hs, f, t]

theorem inner_overlap (hN : 2 ≤ N.val) (β ρ : ℝ) (R : ℕ) (g : GroupO N) (y : Square L) :
    ⟪vector N L β ρ R, Unitary.U (Facing.law N L β) β g y (vector N L β ρ R)⟫_ℂ =
      (Laplace.overlap (Laplace.kappa ρ R L) (north N) (column g) : ℂ) :=
  (Unitary.inner_U_vector _ _ g y (memLp_V N L β ρ R) (memLp_V N L β ρ R)).trans
    (congrArg Complex.ofReal (overlap hN β ρ R g y))

variable {α : Type*} {l : Filter α} {u : ℝ} {L : α → ℕ+} {g : α → GroupO N}

theorem overlap_limit (hρ : 0 < ρ) (hR : 0 < R) (hL : Tendsto L l atTop)
    (hg : Tendsto (fun i => Real.sqrt (L i).val * dist (column (g i)) (north N)) l (𝓝 u)) :
    Tendsto (fun i => Laplace.overlap (Laplace.kappa ρ R (L i)) (north N) (column (g i)))
      l (𝓝 (Real.exp (-ρ * u^2 / (2 * R)))) := by
  apply Laplace.limit hρ hR hL
  refine hg.congr fun i => ?_
  rw [dist_comm, Subtype.dist_eq, dist_eq_norm_sub]

theorem V_limit (hN : 2 ≤ N.val) (β : ℝ) (hρ : 0 < ρ) (hR : 0 < R)
    (hL : Tendsto L l atTop)
    (hg : Tendsto (fun i => Real.sqrt (L i).val * dist (column (g i)) (north N)) l (𝓝 u))
    (y : ∀ i, Square (L i)) :
    Tendsto (fun i => ∫ z, V N (L i) ρ R z *
        V N (L i) ρ R (z.1, Copy.combined (g i) (y i) z.2)
      ∂Facing.reference N (L i) β)
      l (𝓝 (Real.exp (-ρ * u^2 / (2 * R)))) := by
  simp only [overlap hN]
  exact overlap_limit hρ hR hL hg

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.AngularLimit
end
