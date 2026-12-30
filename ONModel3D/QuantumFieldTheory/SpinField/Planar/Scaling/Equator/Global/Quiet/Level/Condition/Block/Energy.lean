module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Domination.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Local.Arm
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Charge only the volume of one weak-field cube. A row of the
zero-field transverse kernel on this cube is dominated by the
infinite-volume susceptibility at twice its radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block

open Filter MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi boxSum)
open NonGaussian.Threshold (boxSum_pos betaChi_pos)
open NonGaussian.Bridge (sum_response_le)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites)
open Sphere.Probe.Box (pair pair_eq)
open Current.Twist (transverse transverse_nonneg)
open Equator.Window.Ramp
open Equator.Window.Bridge (in_cube displacement)
open Equator.Prior.Sheet (Thin)
open Stress.Fixed (exterior)
open UniqueCFT.Entropy (cmi)

variable {μ : Channel.State} {Λ : Finset Site} {c : Site} {R : ℕ} {m Q : ℝ} {b : ↥Λ → ℝ}

def energy (μ : Channel.State) (m : ℝ) (R : ℕ) := ((R:ℝ)+1)^3 * (m^2 * boxSum μ R)

theorem local_pair (hμ : IsFreeBoundaryState betaChi μ) (hm : 0 ≤ m) (hb : 0 ≤ b)
    (hi : ∀ x : ↥Λ, x.val ∈ move c (box R) → b x ≤ m)
    (ho : ∀ x : ↥Λ, x.val ∉ move c (box R) → b x = 0) : pair 0 b b ≤ energy μ m (2*R) := by
  let S := observedSites Λ (move c (box R))
  have hS (x : ↥Λ) : x ∈ S ↔ x.val ∈ move c (box R) := mem_observedSites _ _ _
  have hX := boxSum_pos hμ (2*R)
  have hc : S.card ≤ (2*R+1)^3 := by
    have h : S.card ≤ (move c (box R)).card :=
      card_le_card_of_injOn Subtype.val (fun x hx => (hS x).mp hx)
        (fun _ _ _ _ he => Subtype.ext he)
    rwa [move,card_map,PhaseDiagram.Pressure.box_card] at h
  have hrow (x : ↥Λ) (hx : x ∈ S) :
      (∑ y, b x * b y * transverse Λ 0 x y) ≤ m^2 * boxSum μ (2*R) := by
    have hsum := sum_response_le hμ le_rfl x (R := 2*R) (s := S) fun y hy => by
      rw [PhaseDiagram.Decay.Radial.mem_box_iff,← Nat.cast_le (α := ℝ),displacement]
      have hx' := in_cube.mp ((hS x).mp hx)
      have hy' := in_cube.mp ((hS y).mp hy)
      rw [dist_comm] at hx'
      push_cast
      linarith only [hx',hy',dist_triangle y.val c x.val]
    rw [← sum_subset (subset_univ S) (fun y _ hy => by
      rw [ho y (mt (hS y).mpr hy),mul_zero,zero_mul])]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (sq_nonneg m))
    rw [mul_sum]
    refine sum_le_sum fun y hy => mul_le_mul ?_ ?_ (transverse_nonneg _ _ _) (sq_nonneg _)
    · rw [sq]
      exact mul_le_mul (hi x ((hS x).mp hx)) (hi y ((hS y).mp hy)) (hb y) hm
    have ht := (kernel_response (Current.Twist.graph Λ) x y)
    change transverse Λ 0 x y = _ at ht
    linarith only [ht,transverse_nonneg (0 : ↥Λ → ℝ) x y]
  rw [pair_eq,← sum_subset (subset_univ S) (fun x _ hx => by
    simp only [ho x (mt (hS x).mpr hx),zero_mul,sum_const_zero])]
  refine (sum_le_sum hrow).trans ?_
  rw [sum_const,nsmul_eq_mul,energy]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- A local upper bound suffices. The positive field outside the cube
can be arbitrarily large. -/
theorem screen (hμ : IsFreeBoundaryState betaChi μ) (hQ : 0 ≤ Q) :
    ∃ (l : ℕ) (A : ℝ), 0 ≤ A ∧ ∀ᶠ t : ℝ in atTop, ∀ᶠ R : ℕ in atTop,
      ∀ {Λ : Finset Site} {c : Site} {o : ↥Λ} {f : ↥Λ → ℝ} {m : ℝ} {P J : Finset Site},
        Isolated o f → ∀ hf : 0 ≤ f, 0 ≤ m → energy μ m (80*R) ≤ 1 →
        o.val ∉ move c (box (40*R)) → (∀ i : ↥Λ, i.val ∈ move c (box (40*R)) → f i ≤ m) →
        move c (box (40*R)) ⊆ Λ → P ⊆ move c (box R) → J ⊆ move c (box (4*R)) →
        Thin J Q → Disjoint P J →
        ∃ Y : Panel, Y.Fits (move c (box (4*R))) (t^l) ∧
          cmi (White.H (graphLaw (ghost betaChi_pos.le o hf) (exterior 0)) (boxSum μ (2*R)))
            (truth P) (truth J ∪ Y.read) (truth (Λ \ move c (box (4*R)))) ≤
            A/t + energy μ m (80*R) := by
  obtain ⟨l,A,hA,h⟩ := Domination.wall hμ hQ
  refine ⟨l,A,hA,?_⟩
  filter_upwards [h] with t ht
  filter_upwards [ht] with R hr
  intro Λ c o f m P J hi hf hm he ho hw hΛ hp hj hs hd
  let a := fun i : ↥Λ => if i.val ∈ move c (box (40*R)) then 0 else f i
  let b := fun i : ↥Λ => if i.val ∈ move c (box (40*R)) then f i else 0
  have ha : 0 ≤ a := fun i => ite_nonneg le_rfl (hf i)
  have hb : 0 ≤ b := fun i => ite_nonneg (hf i) le_rfl
  have h₀ : Isolated o a := ⟨(ite_eq_right ho).trans hi.zero,hi.left,hi.right⟩
  have h₁ : pair 0 b b ≤ energy μ m (80*R) := by
    rw [show 80*R = 2*(40*R) by omega]
    exact local_pair (c := c) hμ hm hb (fun i h => (ite_eq_left h).trans_le (hw i h))
      fun _ h => ite_eq_right h
  obtain ⟨Y,hY,hu⟩ := hr h₀ (ite_eq_right ho : b o = 0) ha hb (h₁.trans he) ho
    (fun _ h => ite_eq_left h) hΛ hp hj hs hd
  have hab : a + b = f := by
    funext i
    by_cases hx : i.val ∈ move c (box (40*R)) <;> simp [a,b,hx]
  have hg : ghost betaChi_pos.le o (add_nonneg ha hb) = ghost betaChi_pos.le o hf := by
    exact congrArg (fun w : {v : ↥Λ → ℝ // 0 ≤ v} => ghost betaChi_pos.le o w.property)
      (show (⟨a+b,add_nonneg ha hb⟩ : {v : ↥Λ → ℝ // 0 ≤ v}) = ⟨f,hf⟩ from Subtype.ext hab)
  rw [hg] at hu
  exact ⟨Y,hY,hu.trans (add_le_add le_rfl h₁)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block
end
