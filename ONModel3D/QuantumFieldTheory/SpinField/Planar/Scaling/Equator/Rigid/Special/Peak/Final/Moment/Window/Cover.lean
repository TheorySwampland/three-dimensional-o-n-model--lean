module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Window.Patch
import Mathlib.Tactic.Linarith

/-! A fixed number of positive tests suffices for every translated window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Metric
open QFTInfra.Foundation (Point)

namespace Test

variable {x p : Point 2} {g : Point 2 → ℝ}

def Narrow (g : Point 2 → ℝ) := ∃ p, Function.support g ⊆ closedBall p (1/2)

def Checks (T : (Point 2 → ℝ) → ℝ) (x : Point 2) (C : ℝ) :=
  ∀ g, Test 1 x g → 0 ≤ g → Narrow g → |T g| ≤ C

def Linear (T : (Point 2 → ℝ) → ℝ) (x : Point 2) :=
  ∀ g, Test 1 x g → ∀ p, T g = 5 * (T (patch g (hat p)) + T (patch g (rest p)))

theorem cover (I : Finset (Point 2)) :
    ∃ K ≥ (1:ℝ), ∀ (x : Point 2) (T : (Point 2 → ℝ) → ℝ) (C : ℝ),
      Linear T x → Checks T x C → 0 ≤ C → ∀ g, Test 1 x g → 0 ≤ g →
      (∀ y ∈ Function.support g, ∃ p ∈ I, y ∈ ball (x+p) (1/4)) → |T g| ≤ K*C := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨1,le_rfl,fun x T C _ h _ g hg hn hc => ?_⟩
    rw [one_mul]
    refine h _ hg hn ⟨x,fun y hy => ?_⟩
    obtain ⟨p,hp,_⟩ := hc y hy
    exact False.elim (Finset.notMem_empty p hp)
  | @insert p I _ ih =>
    obtain ⟨K,hK,hi⟩ := ih
    refine ⟨5*(1+K),by linarith only [hK],fun x T C ht h hC g hg hn hc => ?_⟩
    have ha := h _ (hg.patch_test (hat_mem (x+p)) (hat_smooth _))
      (patch_nonneg hn (fun y => (hat_mem (x+p) y).1))
      ⟨x+p,fun _ hy => hat_support _ (patch_support hy).2⟩

    have hh (y) (hy : y ∈ Function.support (patch g (rest (x+p)))) :
        ∃ q ∈ I, y ∈ ball (x+q) (1/4) := by
      obtain ⟨q,hq,he⟩ := hc y (patch_support hy).1
      rcases Finset.mem_insert.mp hq with rfl|hq'
      · exact False.elim ((patch_support hy).2 (by rw [rest,hat_flat he,sub_self]))
      exact ⟨q,hq',he⟩
    have hb := hi x T C ht h hC _ (hg.patch_test (rest_mem _) (rest_smooth _))
      (patch_nonneg hn (fun y => (rest_mem _ y).1)) hh
    rw [ht g hg (x+p),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<5)]
    exact (mul_le_mul_of_nonneg_left ((abs_add_le ..).trans
      (add_le_add ha hb)) (by norm_num : (0:ℝ)≤5)).trans_eq (by ring)

theorem localize :
    ∃ K ≥ (1:ℝ), ∀ (x : Point 2) (T : (Point 2 → ℝ) → ℝ) (C : ℝ),
      Linear T x → Checks T x C → 0 ≤ C → ∀ g, Test 1 x g → 0 ≤ g → |T g| ≤ K*C := by
  obtain ⟨I,hI⟩ := (isCompact_closedBall (0 : Point 2) 1).elim_finite_subcover
    (fun p => ball p (1/4)) (fun _ => isOpen_ball)
    (fun y _ => mem_iUnion.mpr ⟨y,mem_ball_self (by norm_num)⟩)
  obtain ⟨K,hK,h⟩ := cover I
  refine ⟨K,hK,fun x T C ht hc hC g hg hn => h _ _ _ ht hc hC _ hg hn ?_⟩
  intro y hy
  have hh := hg.localized hy
  rw [one_smul,mem_closedBall] at hh
  obtain ⟨p,hp,hq⟩ := mem_iUnion₂.mp (hI (show y-x ∈ closedBall (0 : Point 2) 1 by
    rwa [mem_closedBall,dist_zero_right,← dist_eq_norm]))
  refine ⟨p,hp,?_⟩
  rwa [mem_ball,dist_eq_norm,← sub_sub,← dist_eq_norm,← mem_ball]

end Test

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
