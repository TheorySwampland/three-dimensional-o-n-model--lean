module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic.Network
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing a common edge list in two charts incurs the same free cost
up to a uniform wall bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic

open MeasureTheory StatisticalMechanics PhaseDiagram
open Planar.Recovery.Plane.Pressure.Thermal (Network Chart bondStart bondStop)
open Planar.Recovery.Plane.Pressure (center wall_uniform wall_disjoint restrict_integral increase attach)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono internalLift)

variable (β : Length.Band)
open LayerBridge.Twist (continuous_graphWeight marginal)

section
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E}

variable {n : ℕ}

def increment (c : Chart G n) (o : ↥(box n)) (A : Finset E) (D : Finset LatticeBond) : ℝ :=
  Real.log (Strip.Pressure.total β o (c.retained A ∪ D)) - Real.log (Strip.Pressure.total β o (c.retained A))

theorem lower (c : Chart G n) (o : ↥(box n)) (A : Finset E) {D : Finset LatticeBond}
    (hD : D ⊆ internalBonds (box n)) :
    increment β c o A D ≤ value β G (c.add A D) - value β G A := by
  let B := c.add A D
  let J := coupling β A
  let L := coupling β (A ∩ c.support)
  let M := coupling β B - J
  have hnonneg (C : Finset E) (e : E) : 0 ≤ coupling β C e :=
    ite_nonneg (Length.in_band β.property).1.le le_rfl
  have hmono {C F : Finset E} (h : C ⊆ F) : coupling β C ≤ coupling β F := by
    intro e
    change coupling β C e ≤ coupling β F e
    by_cases he : e ∈ C
    · simp only [coupling, ite_eq_left he, ite_eq_left (h he), le_refl]
    · simpa only [coupling, ite_eq_right he] using hnonneg F e
  have hAB : A ⊆ B := Finset.subset_union_left
  have hL : 0 ≤ L := hnonneg _
  have hM : 0 ≤ M := fun e => sub_nonneg.mpr (hmono hAB e)
  have hLJ : L ≤ J := hmono Finset.inter_subset_left
  have hJadd : J + M = coupling β B := by
    funext e
    change J e + (coupling β B e - J e) = _
    ring
  have hLadd : L + M = coupling β (B ∩ c.support) := by
    funext e
    change coupling β (A ∩ c.support) e + (coupling β B e - coupling β A e) = _
    by_cases he : e ∈ c.support
    · simp only [coupling, Finset.mem_inter, he, and_true]
      ring
    · have hBA : e ∈ B ↔ e ∈ A := by
        have hd : e ∉ c.liftBonds D := fun hh => he (c.liftBonds_subset D hh)
        simp [B, Planar.Recovery.Plane.Pressure.Thermal.Chart.add, hd]
      simp [coupling, he, hBA]
  have h := increase G.start G.stop hL hM hLJ
  rw [hLadd,hJadd] at h
  change partition β G (B ∩ c.support) * partition β G A ≤
    partition β G B * partition β G (A ∩ c.support) at h
  rw [inner_total β c o B, inner_total β c o A, show c.retained B = c.retained A ∪ D from
    c.retained_add A hD] at h
  have hA := Strip.Pressure.total_pos β o (c.retained A)
  have hB := Strip.Pressure.total_pos β o (c.retained A ∪ D)
  have hh := Real.log_le_log (mul_pos hB (partition_pos β G A)) h
  rw [Real.log_mul hB.ne' (partition_pos β G A).ne',
    Real.log_mul (partition_pos β G B).ne' hA.ne'] at hh
  unfold increment value
  linarith only [hh]

variable [DecidableEq V]

theorem upper {r : ℕ} (c : Chart G (4*r)) (A : Finset E) {D : Finset LatticeBond}
    (hr : 1 ≤ r) (hD : D ⊆ internalBonds (box (r+1))) (hA : c.Sealed A) {C : ℝ}
    (hC : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    value β G (c.add A D) - value β G A ≤ increment β c (center r) A D + 2*C^2 := by
  let o := center r
  let B := c.add A D
  let F := weight β G (A \ c.support)
  let W := fun Z : Finset E => Tube.weight (β : ℝ) o (c.retained Z)
  have hb : D ⊆ internalBonds (box (4*r)) :=
    hD.trans (internal_mono (Angle.box_le_box (by omega)))
  have hret : c.retained B = c.retained A ∪ D := c.retained_add A hb
  have hm (z : ↥(box (4*r)) → Circle) :
      marginal (region (box (4*r)) (cubeWall (4*r))) (W B) z ≤
        Real.exp (2*C^2) * marginal (region (box (4*r)) (cubeWall (4*r))) (W A) z := by
    dsimp only [W]
    rw [hret]
    let _ : Detect.Coupling β := ⟨(Length.in_band β.property).1, β.property.2⟩
    refine Detect.Tube.marginal_upper_lattice o Finset.subset_union_left ?_ ?_ (wall_disjoint hr) hC z
    · exact Finset.union_subset (c.retained_subset A) hb
    · intro e he
      obtain ⟨hu,hn⟩ := Finset.mem_sdiff.mp he
      exact mem_internal.mp (hD ((Finset.mem_union.mp hu).resolve_left hn))
  have hW (Z : Finset E) : Continuous (W Z) := continuous_graphWeight _ _ _
  have ha := attach c.vertex.injective c.outside_vertex (hW B) (hW A)
    (continuous_weight β G _) (fun _ => (Real.exp_pos _).le) (exterior_depends β c hA) hm
  have hs (Z : Finset E) (hZ : Z \ c.support = A \ c.support) :
      (∫ z, F z * W Z (z ∘ c.vertex) ∂XY.product V) = partition β G Z := by
    apply integral_congr_ae
    filter_upwards with z
    dsimp only [F,W,partition]
    rw [← hZ]
    exact split_weight β c o Z z
  rw [hs B (c.add_sdiff_support A D), hs A rfl] at ha
  change partition β G B / Strip.Pressure.total β o (c.retained B) ≤
    Real.exp (2*C^2) * (partition β G A / Strip.Pressure.total β o (c.retained A)) at ha
  rw [hret] at ha
  have hfreeB := Strip.Pressure.total_pos β o (c.retained A ∪ D)
  have hfreeA := Strip.Pressure.total_pos β o (c.retained A)
  have hhostB := partition_pos β G B
  have hhostA := partition_pos β G A
  have hh := Real.log_le_log (div_pos hhostB hfreeB) ha
  rw [Real.log_div hhostB.ne' hfreeB.ne',
    Real.log_mul (Real.exp_pos _).ne' (div_pos hhostA hfreeA).ne',
    Real.log_exp, Real.log_div hhostA.ne' hfreeA.ne'] at hh
  unfold value increment
  linarith only [hh]

end

variable {V E V' E' : Type}
    [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype V'] [DecidableEq V'] [Fintype E'] [DecidableEq E']
    {G : Network V E} {G' : Network V' E'} {r : ℕ}

theorem compare (c : Chart G (4*r)) (c' : Chart G' (4*r)) (A : Finset E) (A' : Finset E')
    {D : Finset LatticeBond} (hr : 1 ≤ r) (hD : D ⊆ internalBonds (box (r+1)))
    (hA : c.Sealed A) (hA' : c'.Sealed A') (he : c.retained A = c'.retained A') {C : ℝ}
    (hC : Angle.UniformCross (box (4*r)) (box (r+1)) (cubeWall (4*r)) C) :
    |(value β G (c.add A D) - value β G A) - (value β G' (c'.add A' D) - value β G' A')| ≤ 2*C^2 := by
  have hDi : D ⊆ internalBonds (box (4*r)) :=
    hD.trans (internal_mono (Angle.box_le_box (by omega)))
  have hl := lower β c (center r) A hDi
  have hl' := lower β c' (center r) A' hDi
  have hu := upper β c A hr hD hA hC
  have hu' := upper β c' A' hr hD hA' hC
  have hc : increment β c (center r) A D = increment β c' (center r) A' D := by
    simp only [increment, he]
  rw [abs_le]
  constructor <;> linarith only [hl,hl',hu,hu',hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Periodic
end
