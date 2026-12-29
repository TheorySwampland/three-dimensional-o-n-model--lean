module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Chart.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Attach
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Increase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A network increment is confined between the free chart increment
and the same increment with a uniform wall cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Chart

open MeasureTheory StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open LayerBridge.Twist
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E}

variable {n : ℕ}

def change (c : Chart G n) (o : ↥(box n)) (A : Finset E) (D : Finset LatticeBond) : ℝ :=
  Real.log (total o (c.retained A ∪ D)) - Real.log (total o (c.retained A))

theorem lower (c : Chart G n) (o : ↥(box n)) (A : Finset E) {D : Finset LatticeBond}
    (hD : D ⊆ internalBonds (box n)) :
    c.change o A D ≤ G.value (c.add A D) - G.value A := by
  let B := c.add A D
  let J := Network.coupling A
  let L := Network.coupling (A ∩ c.support)
  let M := Network.coupling B - J
  have hnonneg (C : Finset E) (e : E) : 0 ≤ Network.coupling C e :=
    ite_nonneg betaChi_pos.le le_rfl
  have hmono {C F : Finset E} (h : C ⊆ F) : Network.coupling C ≤ Network.coupling F := by
    intro e
    change Network.coupling C e ≤ Network.coupling F e
    by_cases he : e ∈ C
    · simp only [Network.coupling, ite_eq_left he, ite_eq_left (h he), le_refl]
    · simpa only [Network.coupling, ite_eq_right he] using hnonneg F e
  have hAB : A ⊆ B := Finset.subset_union_left
  have hL : 0 ≤ L := hnonneg _
  have hM : 0 ≤ M := fun e => sub_nonneg.mpr (hmono hAB e)
  have hLJ : L ≤ J := hmono Finset.inter_subset_left
  have hJadd : J + M = Network.coupling B := by
    funext e
    change J e + (Network.coupling B e - J e) = _
    ring
  have hLadd : L + M = Network.coupling (B ∩ c.support) := by
    funext e
    change Network.coupling (A ∩ c.support) e + (Network.coupling B e - Network.coupling A e) = _
    by_cases he : e ∈ c.support
    · simp only [Network.coupling, Finset.mem_inter, he, and_true]
      ring
    · have hBA : e ∈ B ↔ e ∈ A := by
        have hd : e ∉ c.liftBonds D := fun hh => he (c.liftBonds_subset D hh)
        simp [B, Chart.add, hd]
      simp [Network.coupling, he, hBA]
  have h := increase G.start G.stop hL hM hLJ
  rw [hLadd,hJadd] at h
  change G.partition (B ∩ c.support) * G.partition A ≤
    G.partition B * G.partition (A ∩ c.support) at h
  rw [c.inner_total o B, c.inner_total o A, show c.retained B = c.retained A ∪ D from
    c.retained_add A hD] at h
  have hA := total_pos o (c.retained A)
  have hB := total_pos o (c.retained A ∪ D)
  have hh := Real.log_le_log (mul_pos hB (G.partition_pos A)) h
  rw [Real.log_mul hB.ne' (G.partition_pos A).ne',
    Real.log_mul (G.partition_pos B).ne' hA.ne'] at hh
  unfold Chart.change Network.value
  linarith only [hh]

variable [DecidableEq V]

theorem upper {r : ℕ} (c : Chart G (4*r)) (A : Finset E) {D : Finset LatticeBond}
    (hr : 1 ≤ r) (hD : D ⊆ internalBonds (box (r+1))) (hA : c.Sealed A) {C : ℝ}
    (hC : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    G.value (c.add A D) - G.value A ≤ c.change (center r) A D + 2*C^2 := by
  let o := center r
  let B := c.add A D
  let F := G.weight (A \ c.support)
  let W := fun Z : Finset E => Tube.weight betaChi o (c.retained Z)
  have hb : D ⊆ internalBonds (box (4*r)) :=
    hD.trans (internal_mono (Angle.box_le_box (by omega)))
  have hret : c.retained B = c.retained A ∪ D := c.retained_add A hb
  have hm (z : ↥(box (4*r)) → Circle) :
      marginal (region (box (4*r)) (cubeWall (4*r))) (W B) z ≤
        Real.exp (2*C^2) * marginal (region (box (4*r)) (cubeWall (4*r))) (W A) z := by
    dsimp only [W]
    rw [hret]
    refine Tube.marginal_upper_lattice o Finset.subset_union_left ?_ ?_ (wall_disjoint hr) hC z
    · exact Finset.union_subset (c.retained_subset A) hb
    · intro e he
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp he
      exact mem_internal.mp (hD ((Finset.mem_union.mp hu).resolve_left hn))
  have hW (Z : Finset E) : Continuous (W Z) := continuous_graphWeight _ _ _
  have ha := attach c.vertex.injective c.outside_vertex (hW B) (hW A)
    (G.continuous_weight _) (fun _ => (Real.exp_pos _).le) (c.exterior_depends hA) hm
  have hs (Z : Finset E) (hZ : Z \ c.support = A \ c.support) :
      (∫ z, F z * W Z (z ∘ c.vertex) ∂XY.product V) = G.partition Z := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [F,W,Network.partition]
    rw [← hZ]
    exact c.split_weight o Z z
  rw [hs B (c.add_sdiff_support A D), hs A rfl] at ha
  change G.partition B / total o (c.retained B) ≤
    Real.exp (2*C^2) * (G.partition A / total o (c.retained A)) at ha
  rw [hret] at ha
  have hfreeB := total_pos o (c.retained A ∪ D)
  have hfreeA := total_pos o (c.retained A)
  have hhostB := G.partition_pos B
  have hhostA := G.partition_pos A
  have hh := Real.log_le_log (div_pos hhostB hfreeB) ha
  rw [Real.log_div hhostB.ne' hfreeB.ne',
    Real.log_mul (Real.exp_pos _).ne' (div_pos hhostA hfreeA).ne',
    Real.log_exp, Real.log_div hhostA.ne' hfreeA.ne'] at hh
  unfold Network.value Chart.change
  linarith only [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Chart
end
