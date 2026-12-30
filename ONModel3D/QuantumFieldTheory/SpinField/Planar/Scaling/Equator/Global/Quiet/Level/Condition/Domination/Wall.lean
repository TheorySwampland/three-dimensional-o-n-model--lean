module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Domination.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Domination.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Exterior.Factor
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Positivity

/-! In each small cube, one bounded-precision report screens the
inner reading from the entire true exterior, even in a positive field
and with a pre-existing sparse record. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (betaChi_pos)
open Stress.Fixed (exterior)
open Stress.Fixed.Construction (cubeWall)
open Stress.Fixed.Construction.WallGate (Cost cost_inner moved_inside cube_disjoint)
open Equator.Window.Ramp
open Equator.Prior.Sheet (window window_region Thin cube_mono)
open Budget.Trial.Relay.Collar (Dominates)
open Sphere.Probe.Box (pair)
open UniqueCFT.Entropy (cmi)

variable {ν : Channel.State} {C Q : ℝ} {Λ : Finset Site} {o : ↥Λ} {a : ↥Λ → ℝ}
    {c : Site} {R : ℕ}

private theorem dominate (hR : 0 < R) (ha : 0 ≤ a)
    (ho : o.val ∉ move c (box (40*R))) (hz : ∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → a i = 0)
    (hΛ : move c (box (40*R)) ⊆ Λ) (hc : 0 < C)
    (h : Cost betaChi (box (4*(10*R))) (box (10*R)) (cubeWall (4*(10*R))) C) :
    Dominates (graphLaw (ghost betaChi_pos.le o ha) (exterior 0))
      (volumeLaw betaChi (move c (box (40*R))) 0 (exterior 0)) (window c R) C := by
  have he := h.move_by c
  rw [show 4*(10*R) = 40*R by omega] at he
  intro F hf hp hl
  refine graph_bound o ha ho hz hΛ (cube_mono (by omega)) (map_subset_map.mpr sdiff_subset)
    ?_ (moved_inside _ (by omega)) hc he hf hp (hl.mono (coe_subset.mpr (cube_mono (by omega))))
  have hd := cube_disjoint (show 1 ≤ 10*R by omega)
  rw [show 4*(10*R) = 40*R by omega] at hd
  exact (Finset.disjoint_map _).mpr hd

/-- The constant and the precision exponent are uniform in the
strength of the remote field. Only the added field b is charged. -/
theorem wall (hν : IsFreeBoundaryState betaChi ν) (hQ : 0 ≤ Q) :
    ∃ (l : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {Λ : Finset Site} {c : Site} {o : ↥Λ} {a b : ↥Λ → ℝ} {P J : Finset Site},
        Isolated o a → b o = 0 → ∀ (ha : 0 ≤ a) (hb : 0 ≤ b), pair 0 b b ≤ 1 →
        o.val ∉ move c (box (40*R)) → (∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → a i = 0) →
        move c (box (40*R)) ⊆ Λ → P ⊆ move c (box R) → J ⊆ move c (box (4*R)) →
        Thin J Q → Disjoint P J →
        ∃ Y : Panel, Y.Fits (move c (box (4*R))) (t^l) ∧
          cmi (White.H (graphLaw (ghost betaChi_pos.le o (add_nonneg ha hb)) (exterior 0))
            (boxSum ν (2*R))) (truth P) (truth J ∪ Y.read) (truth (Λ \ move c (box (4*R)))) ≤
            A/t + pair 0 b b := by
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  obtain ⟨l,p,B,hp,hB,hf⟩ := Report.forecasts hν hQ
  let q := Real.conjExponent p
  refine ⟨l,3*C + C*B + Real.exp ((2*q)^2),by positivity,?_⟩
  filter_upwards [hf,eventually_gt_atTop 0] with t ht ht'
  filter_upwards [ht,eventually_gt_atTop 0] with R hr hR
  intro Λ c o a b P J h₀ hb₀ ha hb hw ho hz hΛ hP hJ hj hd
  let I := move c (box (4*R))
  let U := window c R
  have hi : I ⊆ U := cube_mono (by omega)
  have hn : neighborhood I ⊆ U := (neighbor_ball _ _).trans (cube_mono (by omega))
  have hU : U ⊆ move c (box (40*R)) := cube_mono (by omega)
  have hIΛ := hU.trans hΛ
  have hμ := window_region (c := c) hR (cube_mono (by omega : 20*R ≤ 40*R)) (exterior 0)
  obtain ⟨Y,hY,h⟩ := hr (exterior 0) (Subset.refl _) (hJ.trans hi) hj hP hd
    (sdiff_subset : U \ I ⊆ U) sdiff_disjoint
  have hm := dominate hR ha ho hz hΛ hC (hc _ (by omega))
  obtain ⟨hx⟩ := Change.ghost_exterior hμ hn hIΛ (o := o) (fun h => ho (hU (hi h))) ha
    (fun i h => hz i (hU (hi h))) (exterior 0)
  exact ⟨Y,hY,link h h₀ hb₀ ha hb _ hC.le hm hx (hP.trans (cube_mono (by omega))) hJ hY.1
    (Real.HolderConjugate.conjExponent hp) ht' hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Domination
end
