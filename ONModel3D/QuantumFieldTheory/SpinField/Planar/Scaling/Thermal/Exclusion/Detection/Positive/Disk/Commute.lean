module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Cut

/-! Approximation by bounded operators commuting with the full
square transfers vacuum estimates to individual physical states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)

def Outside (hh : 1 ≤ h) (A : State →L[ℝ] State) : Prop :=
  ∀ T : Square.Map h, ∀ x, A ((extension hh).act T x) = (extension hh).act T (A x)

theorem edge (hh : 1 ≤ h) {A : State →L[ℝ] State} (ha : Outside hh A)
    (T : Square.Map h) {B : ℝ} (hb : ‖A‖ ≤ B) (ht : ‖T‖ ≤ 1) (v : State) :
    dist ((extension hh).act T v) v ≤
      2 * dist (A origin) v + B * dist ((extension hh).act T origin) origin := by
  let P := (extension hh).act T
  have hP : ‖P‖ ≤ 1 := ((extension hh).norm T).trans ht
  have h₁ : dist (P v) (P (A origin)) ≤ dist (A origin) v := by
    rw [dist_comm (A origin),dist_eq_norm,dist_eq_norm,← map_sub]
    exact (P.le_of_opNorm_le hP _).trans_eq (one_mul _)
  have h₂ : dist (P (A origin)) (A origin) ≤ B * dist (P origin) origin := by
    rw [show P (A origin) = A (P origin) from (ha T origin).symm,
      dist_eq_norm,dist_eq_norm,← map_sub]
    exact A.le_of_opNorm_le hb _
  change dist (P v) v ≤ _
  linarith only [dist_triangle (P v) (P (A origin)) v,
    dist_triangle (P (A origin)) (A origin) v,h₁,h₂]

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {hd : ∀ i, 1 ≤ d i}
  {v : ι → State}

def Remote (l : Filter ι) (hd : ∀ i, 1 ≤ d i) (v : ι → State) : Prop :=
  ∀ ε > (0:ℝ), ∃ B ≥ (0:ℝ), ∀ᶠ i in l, ∃ A : State →L[ℝ] State,
    Outside (hd i) A ∧ ‖A‖ ≤ B ∧ dist (A origin) (v i) ≤ ε

theorem remote_origin : Remote l hd (fun _ => origin) := by
  intro ε hε
  exact ⟨1,zero_le_one,.of_forall fun _ => ⟨ContinuousLinearMap.id ℝ _,
    fun _ _ => rfl,ContinuousLinearMap.norm_id_le,by simpa using hε.le⟩⟩

def Responds (hh : 1 ≤ h) (x : State) (δ ε : ℝ) : Prop :=
  ∀ T : Square.Map h, ‖T‖ ≤ 1 → dist ((extension hh).act T origin) origin ≤ δ →
    dist ((extension hh).act T x) x ≤ ε

theorem Responds.mono {hh : 1 ≤ h} {x : State} {δ η ε : ℝ}
    (hr : Responds hh x δ ε) (he : η ≤ δ) : Responds hh x η ε :=
  fun T ht hx => hr T ht (hx.trans he)

theorem Remote.responds (hv : Remote l hd v) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ i in l, Responds (hd i) (v i) δ ε := by
  obtain ⟨B,hB,hv⟩ := hv (ε/4) (by positivity)
  refine ⟨(ε/2)/(B+1),by positivity,?_⟩
  filter_upwards [hv] with i hi
  obtain ⟨A,ha,hb,hx⟩ := hi
  intro T ht ho
  refine (edge (hd i) ha T hb ht _).trans ?_
  have hr := (le_div_iff₀ (by positivity : 0 < B+1)).mp ho
  have hp := dist_nonneg (x := (extension (hd i)).act T origin) (y := origin)
  linarith only [hx,hr,hp]

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
