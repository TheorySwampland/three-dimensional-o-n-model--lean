module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Primary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CrossEdge
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected

/-! Joint translation against a lowest state. A straight segment of
translations may meet one of the forbidden origins. Instead we work
on the whole translation ball minus those finitely many points. Its
connectedness is preserved because the ambient dimension is three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window

open Critical Scaling Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open scoped Topology InnerProductSpace ContDiff

variable {ι κ : Type} {μ : FieldLaw 2}
    {K : Kernel 2} {G : ScalarStressKernel 2 (Fin 2)} {Δ : ℝ}

open Insertion.Radial (Space Lowest Good state state_deriv)
open Insertion.Wick (radius_comp)

variable {v : Space G Δ} {n : ℕ} {z : Config 2 n} {u : Point 2}

private theorem connected_ball {S : Set (Point 2)} (hs : S.Finite) :
    IsPreconnected (Metric.ball (0 : Point 2) (1/3) \ S) := by
  let e : OpenPartialHomeomorph (Point 2) (Point 2) :=
    OpenPartialHomeomorph.univBall 0 (1/3)
  have hs₀ : e.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have ht : e.target = Metric.ball 0 (1/3) :=
    OpenPartialHomeomorph.univBall_target _ (by norm_num)
  have hi : Function.Injective e := Set.injOn_univ.mp (hs₀ ▸ e.injOn)
  have hS : (e ⁻¹' S).Finite := hs.preimage hi.injOn
  have hd : 1 < Module.rank ℝ (Point 2) :=
    Module.one_lt_rank_of_one_lt_finrank (by simp [Point])
  have he : e '' (e ⁻¹' S)ᶜ = Metric.ball 0 (1/3) \ S := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨ht ▸ e.map_source (hs₀.symm ▸ Set.mem_univ y), hy⟩
    · rintro ⟨hx, hn⟩
      have h := e.right_inv (ht.symm ▸ hx)
      exact ⟨e.symm x, fun hh => hn (h ▸ (show e (e.symm x) ∈ S from hh)), h⟩
  rw [← he]
  have hce : Continuous e := OpenPartialHomeomorph.continuous_univBall _ _
  exact (hS.countable.isConnected_compl_of_one_lt_rank hd).isPreconnected.image _ hce.continuousOn

private def moves (z : Config 2 n) : Set (Point 2) :=
  Metric.ball 0 (1/3) \ Set.range (fun i => -z i)

private theorem good_move (hz : Good z) (hb : ∀ i, radius (z i) < 1/3) (hu : u ∈ moves z) :
    Good (fun i => z i + u) := by
  refine ⟨fun _ _ h => hz.1 (add_right_cancel h), ?_, ?_⟩
  · intro i he
    exact hu.2 ⟨i, (eq_neg_of_add_eq_zero_right he).symm⟩
  · intro i
    have ht := radius_comp (z i + u) (z i)
    rw [add_sub_cancel_left] at ht
    have hu' : ‖u‖ < 1/3 := by simpa only [Metric.mem_ball, dist_zero_right] using hu.1
    have hru : radius u ≤ 2 * ‖u‖ := Collision.Ring.radius_le_two_norm u
    linarith [hb i]

private theorem moved_deriv (hc : G.IsConformal (fun _ => Δ)) (hv : Lowest v)
    (l : Fin n → Fin 2) (hu : Good (fun i => z i + u)) :
    HasFDerivAt (fun t : Point 2 => ⟪v, state G Δ l (fun i => z i + t)⟫_ℝ) (0 : Point 2 →L[ℝ] ℝ) u := by
  let D : Point 2 →L[ℝ] Config 2 n :=
    ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ _
  have hd : HasFDerivAt (fun t : Point 2 => fun i => z i + t) D u :=
    D.hasFDerivAt.const_add z
  have h := (innerSL ℝ v).hasFDerivAt.comp u ((state_deriv hc l hu).comp u hd)
  refine h.congr_fderiv ?_
  exact ContinuousLinearMap.ext fun t => hv.translated l hu t

theorem lowest_translate (hc : G.IsConformal (fun _ => Δ)) (hv : Lowest v)
    (l : Fin n → Fin 2) (hz : Good z) (hb : ∀ i, radius (z i) < 1/3)
    (hu : ‖u‖ < 1/3) (hz' : Good (fun i => z i + u)) :
    ⟪v, state G Δ l z⟫_ℝ = ⟪v, state G Δ l (fun i => z i + u)⟫_ℝ := by
  have hf := Set.finite_range (fun i => -z i)
  have ho : IsOpen (moves z) := Metric.isOpen_ball.sdiff hf.isClosed
  have h₀ : (0 : Point 2) ∈ moves z := by
    refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
    rintro ⟨i, hi⟩
    exact hz.2.1 i (neg_eq_zero.mp hi)
  have h₁ : u ∈ moves z := by
    refine ⟨by simpa only [Metric.mem_ball, dist_zero_right] using hu, ?_⟩
    rintro ⟨i, hi⟩
    exact hz'.2.1 i (by simp only [← hi, add_neg_cancel])
  let F := fun t : Point 2 => ⟪v, state G Δ l (fun i => z i + t)⟫_ℝ
  have hd : ∀ t ∈ moves z, HasFDerivAt F (0 : Point 2 →L[ℝ] ℝ) t :=
    fun t ht => moved_deriv hc hv l (good_move hz hb ht)
  have he := ho.is_const_of_fderiv_eq_zero (connected_ball hf)
    (show DifferentiableOn ℝ F (moves z) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hd t ht).fderiv) h₀ h₁
  simpa only [F, add_zero] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window
end
