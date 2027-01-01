module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Buffer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Stack.Rigid.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Pencil.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Price the two local buffers on the same source as the pencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial

open Set Metric Real Filter MeasureTheory
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Pointwise ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {τ : ℝ}
    {δ B : ℝ}

local notation "𝓜" => planeNet G.net

def Buffered (G : Ground H) (x : H) :=
  ∃ B > (0:ℝ), ∃ ε > (0:ℝ), ∀ a ∈ Ioc 0 ε,
    Stack.Buffer.Price x (planeNet G.net) a (10^8) B

theorem buffered (hm : Seamless 𝓜) (hv : Vacuum (ξ τ))
    {l₀ : ℝ} (hl : 0 < l₀) (hd : 0 < δ) (hb : 0 < B)
    (h : Strong.Hinge.Priced (ξ τ) 𝓜 l₀ δ B) : Buffered G (ξ τ) := by
  obtain ⟨A,ε,hA,he,hh⟩ := Stack.Buffer.price hm hl hd (by norm_num : (0:ℝ) < 10^8)
  exact ⟨A*B,mul_pos hA hb,ε,he,fun a ha => hh a ha B hb _ hv h⟩

structure Inputs (G : Ground H) (ξ : ℝ → H) (τ : ℝ) : Prop where
  frame : Seamless (planeNet G.net)
  vacuum : Vacuum (ξ τ)
  rotations : Corner.Rotations G ξ
  line : Disk.Rotation.Line G ξ
  rigid : Stack.Rigid.Law G ξ
  buffers : Buffered G (ξ τ)
  rates : Pencil.Rates G (ξ τ)

theorem inputs {F : ℝ → ℝ} {Δ : ℝ} (h : Wing.Ready G ξ F Δ)
    (hr : Stack.Rigid.Law G ξ)
    (hp : ∀ᶠ τ in atTop, Pencil.Rates G (ξ τ)) :
    ∀ᶠ τ in atTop, Inputs G ξ τ := by
  obtain ⟨l,t,w,l₀,δ,C,_,_,hs,hC,hn⟩ := h
  filter_upwards [hp,hn (1/2) (by constructor <;> norm_num),
    eventually_gt_atTop (0:ℝ)] with τ ht hh hτ
  dsimp only at hh
  obtain ⟨s,hv⟩ := hh
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have hm : Seamless 𝓜 := ⟨q.planar,q.circles⟩
  exact ⟨hm,s.vacuum,s.rotations,s.line,hr,buffered hm s.vacuum
    (hs.outer.1.trans_le hs.outer.2) (hs.small.1.trans_le hs.reserve) (by positivity) hv,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Coaxial
