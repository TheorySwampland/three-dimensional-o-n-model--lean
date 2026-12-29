module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Span.Reach

/-! Use the common finite testing family to obtain exact full
interior and exterior ranges. Only a positive upper bound for
the unscaled marker frequency is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Recovery.Letter Recovery.Layer.Match
open Stress.Insertion.Radial (Good state)
open QFTInfra.Foundation (Config)
open scoped Topology Classical RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {μ : FieldLaw 2} {ψ : RealTest} {ε : ℝ} {n : ℕ} {x : Config 2 n}

theorem Resolves.full {S : Finset (band Q Δ)} {N m : ℕ} {A : Type} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {v : Model Q Δ m A}
    (h : Resolves S ε) (hc : ∀ w ∈ S, Captured v N ε w) : Inner v ∧ Outer v := by
  let := v.system.finite 3
  constructor
  · apply Span.inner_top v N
    apply h
    intro w hw
    obtain ⟨c,f,hf⟩ := (hc w hw).1
    exact ⟨_,Submodule.smul_mem _ c (Span.inner_mem v N f),hf⟩
  apply Span.outer_top v N
  apply h
  intro w hw
  obtain ⟨T,ht,c,g,hg⟩ := (hc w hw).2
  exact ⟨_,Submodule.smul_mem _ c (Span.outer_mem v N ht g),hg⟩

include s in
theorem resolution (hp : Pack.Probe μ ψ) (e : Tag.Gain) {B C : ℝ}
    (hB : 0 < B) (hC : 0 < C) :
    ∃ ξ τ : ℝ, 0 < ξ ∧ ξ ≤ B ∧ 0 < τ ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        [Nonempty A] {m : ℕ} (v : Model Q Δ m (A × Tag.Bits)),
        Marked Q v.W ψ e.val (ξ*C) τ → Inner v ∧ Outer v := by
  obtain ⟨S,δ,hS,hN⟩ := finite s hp e
  obtain ⟨N,hn⟩ := hN.exists
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), x < B*C :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (mul_pos hB hC))
  have hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x := self_mem_nhdsWithin
  obtain ⟨x,hx,hx',hu⟩ := (hpos.and (hh.and hn)).exists
  obtain ⟨τ,hτ,ht⟩ := (hpos.and hu).exists
  refine ⟨x/C,τ,div_pos hx hC,(div_lt_iff₀ hC).mpr hx' |>.le,hτ,?_⟩
  intro A _ _ _ _ m v hv
  rw [div_mul_cancel₀ _ hC.ne'] at hv
  exact hS.full (N := N) fun w hw => ht w hw v hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
