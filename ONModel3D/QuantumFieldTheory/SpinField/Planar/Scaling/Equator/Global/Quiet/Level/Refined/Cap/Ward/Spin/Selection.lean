module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.One
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The surviving angular labels of an even axial row are zero or an
integer of at least two satisfying the unitarity inequality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin

open Critical
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel)
open Selection.Letter.Packet.Field.Radial (System)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : System Q Δ)
local notation "K" => Stress.magneticExtension (normalizedKernel Q)
local notation "angles₀" => angles s.geometry.conformal s.geometry.bounded
variable {d : ℝ} {W : Submodule ℝ (Space (Stress.magneticExtension (normalizedKernel Q)) Δ)}
local notation "A" => angles₀ d
open QFTInfra.CFT (axis)
variable {v : Primary (Stress.magneticExtension (normalizedKernel Q)) Δ d}

theorem labels {m : ℕ} (hv : v ∈ axial W d) (hn : v ≠ 0)
    (he : (A).C v = ((m:ℝ)*(m+1)) • v) :
    m = 0 ∨ (2 ≤ m ∧ (m:ℝ)+1 ≤ d) := by
  by_cases h : m = 0
  · exact Or.inl h
  have h₁ : m ≠ 1 := by
    intro hm
    subst m
    obtain ⟨_,hf,ht⟩ := mem_axial.mp hv
    exact hn (Conserved.one s v (by norm_num at he; exact he) hf ht)
  have h₂ : 2 ≤ m := by omega
  refine Or.inr ⟨h₂,Conserved.bound (A)
    (angular_positive s.geometry.conformal s.geometry.bounded d) hn ?_ he⟩
  exact_mod_cast (show 1 ≤ m by omega)

def allowed (W : Submodule ℝ (Space K Δ)) (d : ℝ) : Set (Primary K Δ d) :=
  {v | v ∈ axial W d ∧ v ≠ 0 ∧ ∃ m : ℕ,
    (angles₀ d).C v = ((m:ℝ)*(m+1)) • v ∧ (m = 0 ∨ 2 ≤ m ∧ (m:ℝ)+1 ≤ d)}

theorem selected (h : Rotations W) (d : ℝ) :
    Submodule.span ℝ (allowed s W d) = axial W d := by
  refine le_antisymm (Submodule.span_le.mpr fun _ hv => hv.1) ?_
  rw [← axial_span s h d]
  refine Submodule.span_le.mpr ?_
  rintro v ⟨hv,m,he⟩
  by_cases hn : v = 0
  · rw [hn]
    exact Submodule.zero_mem _
  exact Submodule.subset_span ⟨hv,hn,m,he,labels s hv hn he⟩

theorem eliminate (h : Rotations W) {V : Submodule ℝ (Primary K Δ d)}
    (scalar : ∀ v ∈ axial W d, v ≠ 0 → (A).C v = 0 → v ∈ V)
    (higher : ∀ v ∈ axial W d, v ≠ 0 → ∀ m : ℕ, 2 ≤ m → (m:ℝ)+1 ≤ d →
      (A).C v = ((m:ℝ)*(m+1)) • v → v ∈ V) : axial W d ≤ V := by
  rw [← selected s h d]
  refine Submodule.span_le.mpr ?_
  rintro v ⟨hv,hn,m,he,rfl|⟨hm,hd⟩⟩
  · exact scalar v hv hn (by simpa using he)
  exact higher v hv hn m hm hd he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Spin
end
