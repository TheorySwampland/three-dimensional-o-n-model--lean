module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Distance.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Collar.Ambient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial.Average

/-!
# Changing the reference of the first moment

The conditional spin law is the same in either ambient graph. In the
cost of changing its center only a single first moment under the full
state occurs. Its observable is confined to the local exterior layer,
so one deletion comparison suffices for both distances.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open scoped Topology

variable {r m n p : ℕ} {o x y : Site} {s : ℕ → ℝ} {β C : ℝ}

open Relay (Distance)
open Relay.Angle (Invariant)
open LayerBridge.Surface

variable {i : Distance} {ν : Law} {M K : ℝ}

def OwnFirst (i : Distance) (s : ℕ → ℝ) (K : ℝ) (r : ℕ) : Prop :=
  ∀ {n o x}, 2*r ≤ n → x ∈ move o (box n) →
    (∫ σ, i.field (reference n o) r n o x σ ∂(reference n o).toMeasure) ≤ K * s n / s r

theorem change_center (i : Distance) (hν : IsFreeBoundaryState betaChi ν)
    (hr : 1 ≤ r) (hn : 2*r ≤ n) (hx : x ∈ move o (box n))
    (hd : Relay.Collar.Dominates ν (reference n o) (move o (box (32*n))) M) :
    (∫ σ, i.field ν r n o x σ ∂(reference n o).toMeasure) ≤
      2 * (1 + M) * ∫ σ, i.field (reference n o) r n o x σ ∂(reference n o).toMeasure := by
  let f := i.field (reference n o) r n o x
  have hc : Continuous f := i.continuous_score _ _ _ _
  have hy := Distance.inner hn hx
  have hs : neighborhood (move o (box (2*n))) ⊆ move o (box (32*n)) :=
    (Prediction.surround o _).trans
      (Prediction.move_inside (by rw [Prediction.gap_self]; omega))
  have hl : DependsOn f (move o (box (32*n)) : Set Site) :=
    fun _ _ he => i.score_boundary _ _ hy (fun j hj => he j (hs (Finset.mem_sdiff.mp hj).1))
  have hu := hd f hc (i.score_nonneg _ _ _ _) hl
  have ha := inRegion_of_gibbs (free_isGibbs hν)
  have hs' : move o (box (32*n)) ⊆ move o (box (128*n)) :=
    Prediction.move_inside (by rw [Prediction.gap_self]; omega)
  have hl' := (Relay.Reference.local_free hν (hs.trans hs')).inside
  let a := ∫ τ, f τ ∂ν.toMeasure
  have hbnd (σ) : i.field ν r n o x σ ≤ 2 * (f σ + a) :=
    i.score_centered (hl' _ hy).window (ha _ _ le_rfl).window (Invariant.full hν _)
      (ha _ _ le_rfl) σ
  have hi := integrable (reference n o) hc
  refine (integral_mono (integrable (reference n o) (i.continuous_score _ _ _ _))
    ((hi.add (integrable_const a)).const_mul 2) hbnd).trans ?_
  rw [integral_const_mul,integral_add' hi (integrable_const a),integral_const,
    probReal_univ,one_smul]
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) zero_le_two).trans_eq (by unfold f; ring)

theorem full_first (ht : Current.BoundedTwist) (hν : IsFreeBoundaryState betaChi ν)
    (hK : 1 ≤ K) : ∃ K' : ℝ, 1 ≤ K' ∧ ∀ {i : Distance} {s : ℕ → ℝ} {r : ℕ},
      1 ≤ r → OwnFirst i s K r → i.FirstMoment ν s K' r := by
  obtain ⟨M,hM,hd⟩ := Relay.Collar.local_domination ht
  have hm : 1 ≤ 2 * (1 + M) := by linarith only [hM]
  refine ⟨2 * (1 + M) * K,one_le_mul_of_one_le_of_one_le hm hK,?_⟩
  intro i s r hr h n o x hn hx
  refine (change_center i hν hr hn hx (hd ν o n (by omega) (.full hν _))).trans ?_
  exact (mul_le_mul_of_nonneg_left (h hn hx) (zero_le_one.trans hm)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Spatial
end
