module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Gram

/-! A single realization handles the forward charge and the return
charge. The transposed kernel does not require a new selection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)
open Mixing (Resolution reflection distance)
open scoped Topology

theorem FiniteRank.transpose {I : Type} [Fintype I] {K : Kernel I} (h : FiniteRank K) :
    FiniteRank (Positive.transpose K) := by
  obtain ⟨S,f,g,he⟩ := h
  refine ⟨S,g,f,fun x y => ?_⟩
  change K.value (y,x) = _
  rw [he]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

theorem Kernel.transpose_bound {I : Type} [Fintype I] {K : Kernel I}
    {M : ℝ} (h : K.Bound M) : (transpose K).Bound M := by
  intro f hf
  rw [K.swap_action hf hf]
  exact (integral_congr_ae (.of_forall fun x => mul_comm (f x) (K.act f x))).trans_le (h f hf)

namespace Board

variable {ι : Type*} {N : ι → ℕ} {l : Filter ι} {a : ℝ} {P : Fiber}

abbrev Patch (N : ι → ℕ) (a : ℝ) := ∀ i, Kernel ↥(square (size a (N i)))

def adj (J : Patch N a) : Patch N a := fun i => transpose (J i)

variable (b : Board l N a)

abbrev Action := ∀ i, b.H i →L[ℝ] b.H i

def signed : b.Action := fun i => (b.Y i).pull (b.R i)

def conjugate (F : b.Action) : b.Action := fun i => adjoint (F i)

structure Fitted (K : Patch N a) (T : ∀ i, Square.Map (size a (N i))) (F : b.Action) : Prop where
  kernel : ∀ᶠ i in l, FiniteRank (K i) ∧ Implements (K i) (T i) ∧
    ‖T i‖ ≤ 1 ∧ (K i).Bound 1
  first : Tendsto (fun i => dist ((b.B i).act (T i) (b.v 0 i)) (F i (b.v 0 i))) l (𝓝 0)
  second : Tendsto (fun i => dist (adjoint ((b.B i).act (T i)) (b.v 0 i))
      (adjoint (F i) (b.v 0 i))) l (𝓝 0)

theorem select (hn : Tendsto N l atTop) (ha : 0 < a) :
    ∃ (K : Patch N a) (T : ∀ i, Square.Map (size a (N i))), b.Fitted K T b.signed := by
  obtain ⟨K,T,hK,hv⟩ := b.clamp.realize (size_large ha hn) b.cyclic
  exact ⟨K,T,hK,(hv 0).1,(hv 0).2⟩

variable {b} {K : Patch N a} {T : ∀ i, Square.Map (size a (N i))} {F : b.Action}

theorem Fitted.dual (h : b.Fitted K T F) :
    b.Fitted (adj K) (fun i => adjoint (T i)) (b.conjugate F) := by
  constructor
  · filter_upwards [h.kernel] with i hi
    exact ⟨hi.1.transpose,hi.2.1.transpose,(LinearIsometryEquiv.norm_map _ _).trans_le hi.2.2.1,
      Kernel.transpose_bound hi.2.2.2⟩
  · simp only [conjugate,← Extension.dual]
    exact h.second
  · simp only [conjugate,← Extension.dual,ContinuousLinearMap.adjoint_adjoint]
    exact h.first

theorem Fitted.trace (h : b.Fitted K T F)
    {u : ι → ℕ} (hu : ∀ᶠ i in l, 1 ≤ u i) {r : ℝ}
    (ht : Tendsto (fun i => b.energy i (F i) (u i)) l (𝓝 r)) :
    Tendsto (fun i => reflection (read _ (K i)) (read _ (K i)) (u i)) l (𝓝 (r^2)) := by
  have he := b.moving (T := fun i => (b.B i).act (T i)) (U := F) h.first h.second ht
  refine (he.pow 2).congr' ?_
  filter_upwards [h.kernel,b.slit,hu] with i hi hbl hsi
  exact (Layer.pairing (b.rep i) hi.2.1 (hbl (T i) (K i) hi.1 hi.2.1) hsi).symm

def Resolves (b : Board l N a) (F : b.Action) (x : Resolution P) (D : P.E →L[ℝ] P.E) : Prop :=
  ‖D‖ ≤ 1 ∧ ∀ k : ℕ, ∀ u : ι → ℕ,
    Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^(k+3) * a)) →
    Tendsto (fun i => b.energy i (F i) (u i)) l (𝓝 ‖D (x.state (k+3))‖)

variable {x : Resolution P} {D : P.E →L[ℝ] P.E}

theorem Fitted.records (h : b.Fitted K T F) (hn : Tendsto N l atTop) (ha : 0 < a)
    (hx : b.Resolves F x D) : Records l N a x K 1 := by
  refine ⟨h.kernel.mono (fun _ hi => ⟨hi.2.2.2,hi.1⟩),fun k => ?_⟩
  refine ⟨D,hx.1,h.trace ?_ (hx.2 k _ (scale_limit hn ha k))⟩
  filter_upwards [(size_large ha hn).eventually_ge_atTop 1] with i hi
  have h' := Mixing.distance_le (radius a (N i)) k
  unfold radius at h' ⊢
  omega

private theorem ratio (hn : Tendsto N l atTop) (m j : ℕ) (hm : 3 ≤ m+j) :
    Tendsto (fun i => ((2^m*N i : ℕ):ℝ) / N i) l
      (𝓝 ((2:ℝ)^(m+j-3+3) * Axial.width j)) := by
  rw [Nat.sub_add_cancel hm,pow_add,Axial.width,mul_assoc,mul_inv_cancel₀ (by positivity),
    mul_one]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_div_cancel_right₀ _ (by positivity)]

theorem Fitted.axial {j : ℕ} {b : Board l N (Axial.width j)}
    {K : Patch N (Axial.width j)} {T : ∀ i, Square.Map (size (Axial.width j) (N i))}
    {F : b.Action} (h : b.Fitted K T F) (hn : Tendsto N l atTop)
    (hx : b.Resolves F x D) (m : ℕ) (hm : 3 ≤ m+j) :
    Tendsto (fun i => reflection (read _ (K i)) (read _ (K i)) (2^m * N i)) l
      (𝓝 (‖D (x.state (m+j))‖^2)) := by
  have ht := hx.2 _ _ (ratio hn m j hm)
  rw [Nat.sub_add_cancel hm] at ht
  refine h.trace ?_ ht
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact Nat.succ_le_iff.mpr (by positivity)
end Board
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
