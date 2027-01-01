module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Row

/-! Evaluate a finite jet with every real linear coordinate.
If all those coordinate maps belong to a chosen subspace of the
dual, it suffices to test on points separating that subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full

open Finset Module
open UniqueCFT.Rigidity.Arc (Jet)

variable {X Ω I : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {S : Submodule ℝ (X →L[ℝ] ℝ)} {f g : X → Jet ℂ n}

def Normal (S : Submodule ℝ (X →L[ℝ] ℝ)) (f : X → Jet ℂ n) : Prop :=
  ∀ L : Dual ℝ (Jet ℂ n), ∃ t ∈ S, ∀ x, L (f x) = t x

def Separates (S : Submodule ℝ (X →L[ℝ] ℝ)) (p : Ω → X) : Prop :=
  ∀ a ∈ S, (∀ i, a (p i) = 0) → a = 0

theorem Normal.ext {p : Ω → X} (hf : Normal S f) (hg : Normal S g) (hs : Separates S p)
    (h : ∀ i, f (p i) = g (p i)) : f = g := by
  funext x
  rw [← sub_eq_zero,← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro L
  obtain ⟨a,ha,he⟩ := hf L
  obtain ⟨b,hb,hb'⟩ := hg L
  have ht : a = b := sub_eq_zero.mp (hs _ (S.sub_mem ha hb)
    (fun i => by rw [_root_.sub_apply,← he,← hb',h,sub_self]))
  rw [map_sub,he,hb',ht,sub_self]

theorem Normal.sum [Fintype I] {u : I → X → Jet ℂ n} (h : ∀ i, Normal S (u i)) :
    Normal S (fun x => ∑ i, u i x) := by
  intro L
  choose a ha he using fun i => h i L
  exact ⟨∑ i, a i,S.sum_mem (fun i _ => ha i),fun x => by
    simp only [map_sum,he,_root_.sum_apply]⟩

theorem Normal.mul (h : Normal S f) (r : Jet ℂ n) : Normal S (fun x => f x * r) := by
  intro L
  obtain ⟨a,ha,he⟩ := h (L.comp (Algebra.lmul ℝ (Jet ℂ n) r))
  exact ⟨a,ha,fun x => (congrArg L (mul_comm _ _)).trans (he x)⟩

theorem normal_test {T : Values n (X →L[ℝ] ℝ)} (ht : ∀ i, T i ∈ S) :
    Normal S (testAt T) := by
  intro L
  refine ⟨∑ i, L (basis n i) • T i,
    S.sum_mem (fun i _ => S.smul_mem _ (ht i)),fun x => ?_⟩
  simp only [testAt,evaluate,ContinuousLinearMap.apply_apply,map_sum,map_smul,
    _root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full
end
