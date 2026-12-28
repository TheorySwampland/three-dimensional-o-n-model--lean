module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Local.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Near.Scale
import Mathlib.Tactic.Ring

/-!
# A fourth-power current bound in a finite graph chart

Two shell predictions each cost the inverse square of their radius.
The chart is required only around the two observation points.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local


open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory NonGaussian

open Construction Construction.WallGate
open Critical.Cut (box_subset)
open Construction.Displacement (add_mem step_mem)

open Twist
open Construction.Displacement.Report (wall)
open NonGaussian.Threshold (betaChi_pos)
open Critical (mem_box_norm)
variable {V E : Type} {u v : E → V} {φ ψ : Site → V} {N M r s : ℕ}
  {x y : Site} {X Y : Observable}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C : ℝ}

section

variable [Fintype V] {W F : (V → Circle) → ℝ}

theorem abs_average (hW : Continuous W) (hp : ∀ z, 0 < W z) (F : (V → Circle) → ℝ) :
    |Twist.average W F| ≤ Twist.average W (fun z => |F z|) := by
  have ht := total_pos hW hp
  rw [Twist.average, Twist.average, abs_div, abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  refine abs_integral_le_integral_abs.trans_eq ?_
  simp only [abs_mul, abs_of_pos (hp _)]

theorem average_cap (hW : Continuous W) (hp : ∀ z, 0 < W z)
    (hF : Continuous F) (hf : ∀ z, |F z| ≤ C) : |Twist.average W F| ≤ C := by
  refine (abs_average hW hp F).trans ?_
  rw [Twist.average, div_le_iff₀ (total_pos hW hp), ← integral_const_mul]
  exact integral_mono
    ((hF.abs.fun_mul hW).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hW.const_mul C).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun z => mul_le_mul_of_nonneg_right (hf z) (hp z).le)

variable [Fintype E]

theorem predictions [DecidableEq V] (h : Chart u v φ (4*s)) (h' : Chart u v ψ (4*s))
    (hd : Disjoint ((box (4*s)).image φ) ((box (4*s)).image ψ)) (hs : 0 < s)
    (hc : Cost betaChi (box (4*s)) (box s) (cubeWall (4*s)) C) (hp : 0 < C)
    (hcX : Continuous X) (hcY : Continuous Y)
    (hX : DependsOn X (box (s-1) : Set Site)) (hY : DependsOn Y (box (s-1) : Set Site)) :
    |Twist.average (graphWeight u v (fun _ => betaChi))
      (fun z => read φ X z * read ψ Y z)| ≤ C^2 * (prediction X s * prediction Y s) := by
  have hx : Continuous (wall s X) := Shell.continuous_gibbsAverage (.of_continuous hcX) hX
  have hy : Continuous (wall s Y) := Shell.continuous_gibbsAverage (.of_continuous hcY) hY
  have hs' := Finset.coe_subset.mpr (box_subset (Nat.sub_le s 1))
  have hx' := Displacement.Report.support hcX.measurable hs (hX.mono hs')
  have hy' := Displacement.Report.support hcY.measurable hs (hY.mono hs')
  have hu := two h h' hd hs hc hp hx.abs hy.abs
    (fun _ _ eq => congrArg abs (hx' eq)) (fun _ _ eq => congrArg abs (hy' eq))
    (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
  rw [walls h h' hs hd hcX hcY hX hY, prediction_wall hcX.measurable,
    prediction_wall hcY.measurable]
  refine (abs_average (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _).trans ?_
  simp only [abs_mul]
  exact hu

end

theorem lifted_eq (φ : Site → V) (i : Fin 3) (x : Site) :
    lifted φ i x = read (fun z => φ (x+z)) (Flow.atom i) := by
  funext z
  have he := Flow.bond_im (fun a => XY.point.symm (z (φ (x+a)))) (0,i)
  simpa only [lifted,read,Flow.atom,Flow.charge,target,add_zero,zero_add,
    Homeomorph.apply_symm_apply,neg_mul,mul_neg] using he.symm

theorem lifted_continuous (φ : Site → V) (i : Fin 3) (x : Site) :
    Continuous (lifted φ i x) := by
  rw [lifted_eq]
  exact continuous_read _ (Flow.atom_continuous i)

theorem lifted_cap (φ : Site → V) (i : Fin 3) (x : Site) (z : V → Circle) :
    |lifted φ i x z| ≤ betaChi := by
  rw [lifted,abs_mul,abs_neg,abs_of_pos betaChi_pos]
  refine mul_le_of_le_one_right betaChi_pos.le ?_
  exact (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe _)

theorem pair_cap [Fintype V] [Fintype E] (u v : E → V) (φ : Site → V)
    (i j : Fin 3) (x y : Site) :
    |Twist.average (graphWeight u v (fun _ => betaChi))
      (fun z => lifted φ i x z * lifted φ j y z)| ≤ betaChi^2 := by
  refine average_cap (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _)
    ((lifted_continuous φ i x).fun_mul (lifted_continuous φ j y)) fun z => ?_
  rw [abs_mul,sq]
  exact mul_le_mul (lifted_cap _ _ _ _) (lifted_cap _ _ _ _) (abs_nonneg _) betaChi_pos.le

private theorem product_rate {R : ℕ} (h : Flow.Predictions R (B*A))
    (hs : 0 < s) (hr : s ≤ R) (i j : Fin 3) (C : ℝ) :
    C^2 * (prediction (Flow.atom i) s * prediction (Flow.atom j) s) ≤
      C^2 * B^2 * A^2 / (s:ℝ)^4 := by
  have hn (k : Fin 3) : 0 ≤ (s:ℝ)^2 * prediction (Flow.atom k) s := by
    rw [prediction_wall (Flow.atom_continuous k).measurable]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  have hi := h s hr i
  have hj := h s hr j
  have he := mul_le_mul_of_nonneg_left (mul_le_mul hi hj (hn j) ((hn i).trans hi)) (sq_nonneg C)
  rw [le_div_iff₀ (by positivity)]
  convert he using 1 <;> ring

theorem at_scale [Fintype V] [Fintype E] {R : ℕ} (h : Chart u v φ (12*R))
    (hx : x ∈ box (8*R)) (hy : y ∈ box (8*R)) (i j : Fin 3)
    (hs : 2 ≤ s) (hr : s ≤ R) (hd : 16*(s:ℝ) < dist x y)
    (hc : Cost betaChi (box (4*s)) (box s) (cubeWall (4*s)) C) (hp : 0 < C)
    (hb : Flow.Predictions R (B*A)) :
    |Twist.average (graphWeight u v (fun _ => betaChi))
      (fun z => lifted φ i x z * lifted φ j y z)| ≤ C^2 * B^2 * A^2 / (s:ℝ)^4 := by
  classical
  have hN : 8*R + 4*s ≤ 12*R := by omega
  have ht : 0 < s := by omega
  have hs' : 1 ≤ s-1 := by omega
  rw [lifted_eq φ i x, lifted_eq φ j y]
  refine le_trans ?_ (product_rate hb ht hr i j C)
  exact predictions (h.shift hx hN) (h.shift hy hN) (h.disjoint hN hx hy hd) ht hc hp
    (Flow.atom_continuous i) (Flow.atom_continuous j)
    ((Flow.atom_local i).mono hs').depends ((Flow.atom_local j).mono hs').depends

/-- A uniform local bound in any finite continuation of the lattice chart. -/
theorem bound (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist) :
    ∃ K : ℝ, 0 < K ∧ ∀ R : ℕ, 1 ≤ R → ∀ A : ℝ, Flow.Record ν R A →
      ∀ {V E : Type} [Fintype V] [Fintype E] {u v : E → V} {φ : Site → V},
        Chart u v φ (12*R) → ∀ x ∈ box (8*R), ∀ y ∈ box (8*R), ∀ i j : Fin 3,
          |Twist.average (graphWeight u v (fun _ => betaChi))
            (fun z => lifted φ i x z * lifted φ j y z)| ≤ K * A^2 / (1+dist x y)^4 := by
  obtain ⟨B,hB,hb⟩ := Flow.record_transfer hν ht
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨K,hK,hk⟩ := Near.scale (betaChi^2) (C^2 * B^2)
    (pow_pos betaChi_pos _) (by positivity)
  refine ⟨K,hK,?_⟩
  intro R _ A hA V E _ _ u v φ h x hx y hy i j
  have hd : dist x y ≤ 16*(R:ℝ) := by
    rw [dist_eq_norm]
    have he := (norm_sub_le x y).trans (add_le_add (mem_box_norm.mp hx) (mem_box_norm.mp hy))
    push_cast at he
    linarith only [he]
  exact hk R A (dist x y) _ hA.1 dist_nonneg hd (pair_cap u v φ i j x y) fun s hs hr hdist =>
    at_scale h hx hy i j hs hr hdist (hc s hs) hC (hb R A hA)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Local
end
