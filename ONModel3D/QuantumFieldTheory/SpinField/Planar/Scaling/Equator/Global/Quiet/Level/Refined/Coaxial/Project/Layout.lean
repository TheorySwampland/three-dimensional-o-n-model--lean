module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Coaxial.Project.Advance

/-! Choose both curvature readings once for the chart family. Every
standard latitude then gets a full layout with the original physical price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Biarc
open Bow.Fan (Chart Wide Sweep radialSize)
open Latitude (widths belt)
open Stack.Portal (Rigid place)
open Refined.Stack (Local stage probe)
open scoped Pointwise RealInnerProductSpace

variable {a b u U s t θ r w C E β ε : ℝ} {X Y : ℝ → Set ℂ}
    {g : Chart} {Q : ℝ → Rigid} {T V M N : ℝ → ℝ} {x : Space} {z y : ℂ}
    {A B : Set ℂ}

open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H}

local notation "𝓜" => planeNet G.net

variable {d : ℝ}

namespace Packet

variable (h : Packet E C β θ a b U u s t ε g X Y Q T V M N)
    (hd : Transit θ a b U s t d g Q)
include h hd

theorem layout (hm : Seamless 𝓜) (hg : Corner.Rotations G ξ)
    (hl : Disk.Rotation.Line G ξ) (hw : Stack.Rigid.Law G ξ) (τ : ℝ) :
    ∃ κ κ' : ℝ → ℝ, Stack.Buffer.Ready (10^8) κ ∧ Stack.Buffer.Ready (10^8) κ' ∧
      ∀ w ∈ widths, ∃ P Q' Z, Stack.Layout 𝓜 (ξ τ) a w d P Q' Z
        (Sector.path G (ξ τ) θ g b U s t) κ κ' := by
  have ha : a ∈ Ioc 0 (1/10^40:ℝ) := ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩
  have he : |ε| ≤ 1 := by rw [abs_of_pos h.error.1]; exact h.error.2.trans (by norm_num)
  obtain ⟨κ,hκ,h₁⟩ := Stack.Buffer.support ha
    (show |-a| = a by rw [abs_neg,abs_of_pos h.chord.1])
    he h.wide h.near_width h.view.near_left h.view.tilt_left
  obtain ⟨κ',hκ',h₂⟩ := Stack.Buffer.support ha (abs_of_pos h.chord.1)
    he h.wide h.near_width h.view.near_right h.view.tilt_right
  refine ⟨κ,κ',hκ,hκ',fun w hw' => ⟨fun r => draw θ Q w r (stage g r b U s),
    fun r => draw θ Q w r (stage g r b U t),fun r => draw θ Q w r (probe g r b U),?_⟩⟩
  exact ⟨fun _ hr => h.rung hd hw' hr hm hg hl,
    fun r hr => (h.spherical hd hw' hr).protect hm
      ⟨h.chord.1,h.chord.2.trans (by norm_num)⟩ (h₁ r) (h₂ r),
    fun _ hr => h.draw_bounded hr.1 hw' subset_union_right,
    fun _ hr _ hr' he' => h.advance hd hw' hr hr' he',
    fun _ hr => (h.draw_path hr.1 hw' hw τ).le⟩

end Packet

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
end
