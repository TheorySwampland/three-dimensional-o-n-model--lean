module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Source
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Detector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Anchor
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! The normalized point and vacuum columns and their detecting rows at the cluster law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical hiding word
open Stress (magneticExtension)
open Stress.Shear.Positive (vacuum)
open Stress.Fusion.Odd
open Stress.Insertion.Radial (vector_eq_state)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum (empty_fixed norm_one)
open Mobius.Table (word state state_word)
open scoped InnerProductSpace

namespace Spectrum

variable {Q : FieldLaw 2} {Δ B : ℝ} {κ : Type} [Fintype κ]
    {f : (κ → ℝ) →L[ℝ] space Q Δ} {g : space Q Δ →L[ℝ] κ → ℝ}
    {D : (κ → ℝ) →L[ℝ] κ → ℝ}
    (s : Spectrum Q Δ) (hB : 1 < B) (h : Control (radial (normalizedKernel Q) Δ B) f g D (B^3))

local notation "K" => normalizedKernel Q

theorem vacuum_state (Q : FieldLaw 2) (Δ : ℝ) :
    vacuum (normalizedKernel Q) Δ = state (normalizedKernel Q) Δ 1 := by
  have hw : word ∅ = 1 := by rw [word,Finset.prod_empty]
  rw [vacuum,vector_eq_state,← hw,state_word]
  refine congrArg₂ (Stress.Insertion.Radial.state (magneticExtension (normalizedKernel Q)) Δ
    (n := 0)) ?_ ?_ <;> exact funext fun i => Fin.elim0 i

include s hB h

theorem vacuum_channel :
    ∃ (e : (Fin 1 → ℝ) →L[ℝ] space Q Δ) (v : κ → ℝ),
      Channel ((1:ℝ) • radial K Δ B) f g D e (1/2) ∧
      (∀ c, e (Pi.single c 1) = state K Δ 1) ∧
      ∀ y : Fin 1 → ℝ, (∀ _ : Fin 1, ∑ j, v j * g (e y) j = 0) → y = 0 := by
  let w : Fin 1 → space Q Δ := fun _ => vacuum K Δ
  have hw : Orthonormal ℝ w := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    rw [ite_eq_left (Subsingleton.elim i j)]
    exact norm_one s.system
  have hs := Source.channel s.system hB (show (0:ℝ) ≤ 3 by norm_num) h one_pos hw
    (fun _ => empty_fixed s.system) (fun x hx => by
      rw [Fin.sum_univ_one]
      exact s.empty x hx)
  rw [Real.rpow_zero] at hs
  obtain ⟨n,hn⟩ := hs.rows
  refine ⟨_,n 0,hs,fun c => ?_,fun y hy => hn y fun i => ?_⟩
  · rw [Source.single,one_smul]
    exact vacuum_state Q Δ
  · rw [Subsingleton.elim i 0]
    exact hy 0

theorem point_channel {a : ℝ} (ha : 0 < a) :
    ∃ (e : (Fin 2 → ℝ) →L[ℝ] space Q Δ) (v : Fin 2 → κ → ℝ),
      Channel (B^Δ • radial K Δ B) f g D e (1/2) ∧
      (∀ c, e (Pi.single c 1) = a • Magnet.state K Δ c) ∧
      ∀ y : Fin 2 → ℝ, (∀ i, ∑ j, v i j * g (e y) j = 0) → y = 0 := by
  have hs := Source.channel s.system hB (show Δ ≤ 3 by linarith only [s.small]) h ha
    s.system.geometry.orthonormal s.system.geometry.eigen s.point
  obtain ⟨n,hn⟩ := hs.rows
  exact ⟨_,n,hs,fun c => Source.single _ c a,hn⟩

end Spectrum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
