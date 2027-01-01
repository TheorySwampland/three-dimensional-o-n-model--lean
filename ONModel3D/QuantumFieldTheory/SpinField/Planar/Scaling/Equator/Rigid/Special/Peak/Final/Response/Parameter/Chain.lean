module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Directional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Tangent
import Mathlib.Tactic.Positivity

/-! Sum over the ordered partitions in the smooth chain rule, keeping
the actual contracted vectors at every term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ}


theorem chain {u : E → G} {r : G → ℝ} (hu : ContDiff ℝ ∞ u) (hr : ContDiff ℝ ∞ r)
    (p : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (r ∘ u) p v =
      ∑ s : OrderedFinpartition n, iteratedFDeriv ℝ s.length r (u p)
        (fun i => iteratedFDeriv ℝ (s.partSize i) u p (v ∘ s.emb i)) := by
  rw [iteratedFDeriv_comp hr.contDiffAt hu.contDiffAt (by simp),
    FormalMultilinearSeries.taylorComp]
  exact map_sum (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E) ℝ v) _ _

theorem scalar_chain {u : E → ℝ} {r : ℝ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hr : ContDiff ℝ ∞ r) (p : E) (v : Fin n → E) :
    iteratedFDeriv ℝ n (r ∘ u) p v =
      ∑ s : OrderedFinpartition n, (∏ i, iteratedFDeriv ℝ (s.partSize i) u p
        (v ∘ s.emb i)) * iteratedDeriv s.length r (u p) := by
  rw [chain hu hr]
  exact Finset.sum_congr rfl fun _ _ => iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod

def orderPrice (n : ℕ) : ℝ := Fintype.card (OrderedFinpartition n)

theorem order_pos (n : ℕ) : 0 < orderPrice n := by
  unfold orderPrice
  exact_mod_cast Fintype.card_pos

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
