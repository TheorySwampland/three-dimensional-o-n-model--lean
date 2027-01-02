module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Inverse.Block
import Mathlib.Tactic.Abel

/-! A homogeneous weighted row determines its actual radial trajectory. The simultaneous normalization of both point colors kills the full fixed space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse

open Filter Network.Flow
open Channel (rest)
open scoped InnerProductSpace Topology

variable {H K W V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [NormedSpace ℝ K]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {t : H →L[ℝ] H} {f : K →L[ℝ] H} {g : H →L[ℝ] K} {D : K →L[ℝ] K}
    {e : W →L[ℝ] H} {N : K →L[ℝ] W} {q : ℝ}

variable [CompleteSpace H] (h : Channel t f g D e q) (hp : ∀ x, 0 ≤ ⟪x,t x⟫_ℝ)
    (hi : ∀ w, N (g (e w)) = 0 → w = 0) (k : ℕ)
    (X : ℤ → K × W) (hb : ∀ n, ‖X n‖ ≤ 1)
    (hx : ∀ n, HasSum (fun j => kernel t f g D e N j (X (n+offset k j))) 0)

local notation "R" => rest t f g D
local notation "B" => source t f g D e
local notation "S" => memory R B k X

include h hb hx

theorem read (n : ℤ) :
    (X n).1 = g (S n - e (X n).2) ∧ N (X n).1 = 0 := by
  have hz := hx n
  rw [← hasSum_nat_add_iff' 1,Finset.sum_range_one,
    show offset k 0 = 0 by simp [offset],add_zero,zero_sub] at hz
  have he := ((ContinuousLinearMap.inl ℝ K W).comp g).hasSum
    (memory_sum B k X h hb n)
  have hh : -(g (S n),(0:W)) = -initial g e N (X n) := he.neg.unique hz
  have hr : (g (S n),(0:W)) = ((X n).1 + g (e (X n).2),N (X n).1) :=
    neg_injective hh
  have h₁ := congrArg Prod.fst hr
  change g (S n) = (X n).1 + g (e (X n).2) at h₁
  rw [map_sub,h₁,add_sub_cancel_right]
  exact ⟨rfl,(congrArg Prod.snd hr).symm⟩

theorem propagated (n : ℤ) :
    S n - e (X n).2 = t (S (n-k) - e (X (n-k)).2) - e (X n).2 := by
  have hr := (read h k X hb hx (n-k)).1
  rw [memory_step B k X h hb n,source_apply,hr]
  have he (x : H) : R x = t x - t (f (D (g x))) := by
    change t (x - f (D (g x))) = _
    rw [map_sub]
  rw [he,he,map_sub g,map_sub D,map_sub f,map_sub,map_sub]
  abel

include hp hi

theorem unique : ∀ n, X n = 0 := by
  let U (n : ℤ) := S n - e (X n).2
  have hu : ∃ C, ∀ n, ‖U n‖ ≤ C := by
    obtain ⟨C,hC⟩ := memory_bound B k X h hb
    refine ⟨C+‖e‖,fun n => (norm_sub_le ..).trans (add_le_add (hC n) ?_)⟩
    exact (e.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _)
      ((norm_snd_le (X n)).trans (hb n)))
  have hn (n : ℤ) : N (g (U n)) = 0 := by
    obtain ⟨h₁,h₂⟩ := read h k X hb hx n
    exact (congrArg N h₁.symm).trans h₂
  intro n
  obtain ⟨h₁,h₂⟩ := zero h hp k U (fun j => (X j).2) hu (propagated h k X hb hx) hi hn n
  exact Prod.ext ((read h k X hb hx n).1.trans ((congrArg g h₁).trans (map_zero g))) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Inverse
end
