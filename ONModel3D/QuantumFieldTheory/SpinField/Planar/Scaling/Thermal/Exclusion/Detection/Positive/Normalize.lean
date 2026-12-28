module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Board

/-! Normalize the selected ground coefficient. The same positive
real constant rescales the continuous kernels and the radial vector.
No lattice-dependent sign choice is necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Selection.Threshold (Fiber)
open Mixing (Resolution reflection)
open scoped InnerProductSpace Topology

namespace Kernel

variable {I : Type} [Fintype I] (K : Kernel I) {s : ℝ}

def scaled (hs : 0 ≤ s) : Kernel I where
  value z := s * K.value z
  continuous := continuous_const.mul K.continuous
  positive z := mul_nonneg hs (K.positive z)

theorem scaled_action (hs : 0 ≤ s) (f : Config I → ℝ) (x : Config I) :
    (K.scaled hs).act f x = s * K.act f x := by
  rw [act,act,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  exact mul_assoc s _ _

theorem scaled_bound (hs : 0 ≤ s) {M : ℝ} (hm : s ≤ M) (hb : K.Bound 1) :
    (K.scaled hs).Bound M := by
  intro f hf
  simp_rw [K.scaled_action hs f,mul_assoc s]
  rw [integral_const_mul]
  have h := hb f hf
  rw [one_mul] at h
  exact (mul_le_mul_of_nonneg_left h hs).trans
    (mul_le_mul_of_nonneg_right hm (integral_nonneg fun _ => mul_self_nonneg _))

theorem scaled_finite (hs : 0 ≤ s) (hf : FiniteRank K) : FiniteRank (K.scaled hs) := by
  obtain ⟨S,f,g,he⟩ := hf
  refine ⟨S,fun i => s • f i,g,fun x y => ?_⟩
  change s * K.value (x,y) = _
  rw [he,Finset.mul_sum]
  simp only [ContinuousMap.smul_apply,smul_eq_mul,mul_assoc]

end Kernel

variable {r : ℕ} {s : ℝ} {P : Fiber}

theorem read_scaled (K : Kernel ↥(square r)) (hs : 0 ≤ s) (σ : SpinConfiguration 2) :
    read r (K.scaled hs) σ = s * read r K σ := by
  change cut (cube r) (embed r) (energy r) (K.scaled hs) (project r σ) =
    s * cut (cube r) (embed r) (energy r) K (project r σ)
  rw [cut,cut,K.scaled_action,mul_div_assoc]

theorem reflected_scaled (K : Kernel ↥(square r)) (hs : 0 ≤ s) (p : ℕ) :
    reflection (read r (K.scaled hs)) (read r (K.scaled hs)) p =
      s^2 * reflection (read r K) (read r K) p := by
  rw [reflection,reflection,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [read_scaled,read_scaled]
  ring

def rescale (s : ℝ) (x : Resolution P) : Resolution P where
  mode e := s • x.mode e
  eigen e := (Selection.Threshold.level P.heat e).smul_mem _ (x.eigen e)
  state k := s • x.state k
  expansion k := by
    have h := (x.expansion k).const_smul s
    simp_rw [smul_comm s] at h
    exact h

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a M : ℝ} {x : Resolution P}
  {K : ∀ i, Kernel ↥(square (size a (N i)))}

theorem Board.Records.scaled (h : Board.Records l N a x K 1)
    (hs : 0 ≤ s) (hm : s ≤ M) :
    Board.Records l N a (rescale s x) (fun i => (K i).scaled hs) M := by
  refine ⟨?_,fun k => ?_⟩
  · filter_upwards [h.1] with i hi
    exact ⟨(K i).scaled_bound hs hm hi.1,(K i).scaled_finite hs hi.2⟩
  obtain ⟨D,hD,hd⟩ := h.2 k
  refine ⟨D,hD,?_⟩
  change Tendsto _ l (𝓝 (‖D (s • x.state (k+3))‖^2))
  rw [map_smul,norm_smul,Real.norm_of_nonneg hs,mul_pow]
  exact (hd.const_mul _).congr fun i => (reflected_scaled (K i) hs _).symm

theorem Board.Records.expansion {χ : P.Charge} (h : Board.Records l N a x K M)
    (hx : P.project χ (x.state 0) = x.state 0) (hd : 0 ≤ P.bottom χ)
    (hm : ‖x.state 0‖ ≤ M) :
    Expansion P χ l N (fun i => read _ (K i)) a M :=
  ⟨offset (x.component hx) 3,(offset_norm _ hd 3).trans hm,h.2⟩
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
