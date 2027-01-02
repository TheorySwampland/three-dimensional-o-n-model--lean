module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Interpolate
import Mathlib.Tactic.Positivity

/-! Interpolation commutes with every fixed matrix and costs a constant depending only on the chosen finite probes. It therefore commutes with the degree-zero measured equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

open Filter Network Meet Resolve
open Word.Arm (Sampling)
open Meet.Weight (Coeff)
open scoped Classical Topology

variable {X D E V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {n : ℕ} {l : Filter ℕ} {w : ℕ → ℝ} {γ η C : ℝ}

set_option maxHeartbeats 1450000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 1536

namespace Budget

omit [NormedSpace ℝ X] [NormedSpace ℝ D] [NormedSpace ℝ E]

variable {f g : Observation X D E} {B : ℝ}

theorem mono (h : Budget γ f C) (hC : C ≤ B) : Budget γ f B :=
  fun x hx y hy t => (h x hx y hy t).trans hC

theorem relax (h : Budget η f C) (hγ : 0 < γ) (he : γ ≤ η) : Budget γ f C := by
  intro x hx y hy t
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hγ.le he t.natAbs)
    (norm_nonneg _)).trans (h x hx y hy t)

theorem sub (hf : Budget γ f C) (hg : Budget γ g B) (hγ : 0 < γ) :
    Budget γ (f-g) (C+B) := by
  intro x hx y hy t
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (weight_pos hγ t).le).trans ?_
  rw [mul_add]
  exact add_le_add (hf x hx y hy t) (hg x hx y hy t)

theorem add (hf : Budget γ f C) (hg : Budget γ g B) (hγ : 0 < γ) :
    Budget γ (f+g) (C+B) := by
  intro x hx y hy t
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (weight_pos hγ t).le).trans ?_
  rw [mul_add]
  exact add_le_add (hf x hx y hy t) (hg x hx y hy t)

end Budget

namespace Probe

variable (p : Probe X D n)

theorem evaluate_sub (f g : X → D → E) (x : X) (y : D) :
    p.evaluate (f-g) x y = p.evaluate f x y - p.evaluate g x y := by
  simp only [expand,Pi.sub_apply,smul_sub,Finset.sum_sub_distrib]

theorem evaluate_add (f g : X → D → E) (x : X) (y : D) :
    p.evaluate (f+g) x y = p.evaluate f x y + p.evaluate g x y := by
  simp only [expand,Pi.add_apply,smul_add,Finset.sum_add_distrib]

theorem evaluate_map (f : X → D → E) (x : X) (y : D) (A : E →L[ℝ] V) :
    p.evaluate (fun z d => A (f z d)) x y = A (p.evaluate f x y) := by
  simp only [expand,map_sum,map_smul]

theorem evaluate_sum {ι : Type} (s : Finset ι) (f : ι → X → D → E) (x : X) (y : D) :
    p.evaluate (fun z d => ∑ i ∈ s, f i z d) x y =
      ∑ i ∈ s, p.evaluate (f i) x y := by
  simp only [expand,Finset.smul_sum]
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem mass (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ K ≥ (0:ℝ), ∀ {γ C : ℝ}, 0 < γ → ∀ {f : Observation X D E},
      Budget γ f C → Budget γ (p.project f) (K*C) := by
  refine ⟨∑ i, ∑ j, ‖p.entry (E := Both E) i j‖,
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      (p.entry (E := Both E) i j).opNorm_nonneg,?_⟩
  intro γ C hγ f h x hx y hy t
  have hu := p.interpolate_bound hγ h
  have ht := p.interpolate_read hγ h x y t
  rw [← Real.norm_of_nonneg (weight_pos hγ t).le,← norm_smul,← ht]
  refine (ContinuousLinearMap.le_opNorm_of_le _ hy).trans ?_
  rw [mul_one]
  refine (branch_bound _ _).trans ((ContinuousMultilinearMap.le_opNorm _ _).trans ?_)
  exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ => norm_nonneg _) (fun _ _ => hx))).trans hu

end Probe

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
