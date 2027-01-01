module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Vector
import Mathlib.Tactic.Ring

/-! Represent the entire fixed part by a single centered coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head


open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Corner.Mix (reading)
open Belt (Paid gaps)
open Cap.Window (head)
open Cap.Match (Represents)
open scoped InnerProductSpace Topology
open Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {P Q R B L : VonNeumannAlgebra H}
    {U : Motion H} {Ω x a : H} {Y : H →L[ℂ] H} {s C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

variable [TopologicalSpace.SeparableSpace H]

theorem vector (w : Vacuum Ω) (l : Ladder P Q R Ω)
    (h : Paid Ω P Q R) (hl : R ≤ B) (hi : M ∅ ≤ P) (ho : Apart (M ∅) Q)
    (he : Approximable (M ∅)) (k : Rail.Prices P Q R Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) :
    ∃ z : H, ∀ x a, ‖x‖ = 1 → Quarter.Pairs u v x a 1 →
      head P Q R M x Ω = (⟪z,a⟫_ℂ).re := by
  have h₁ : Nested P Q B Ω := ⟨l.first,l.last.trans hl,l.core,l.disk,l.beyond.mono (anti l.last),
    l.inner,h.left,k.inner.mono (l.last.trans hl)⟩
  have h₂ : Nested Q R B Ω := ⟨l.last,hl,l.disk,l.hull,l.beyond,l.outer,h.right,k.outer.mono hl⟩
  have hh : truncateRail Q P ≤ truncateRail R P :=
    le_meet.mpr ⟨(truncateRail_le ..).trans l.last,(le_meet.mp le_rfl).2⟩
  have h₃ : Nested P R B Ω := ⟨l.first.trans l.last,hl,l.core,l.hull,l.beyond,l.inner.mono hh,
    h.left.mono w.unit le_rfl (anti l.last),k.full.mono hl⟩
  obtain ⟨_,z₁,_,ha⟩ := h₁.complete w u v
  obtain ⟨_,z₂,_,hb⟩ := h₂.complete w u v
  obtain ⟨_,z₃,_,hc⟩ := h₃.complete w u v
  obtain ⟨_,z₄,_,hd⟩ := empty w l h hl hi ho he u v
  refine ⟨(((2:ℝ)⁻¹:ℝ):ℂ) • (z₁+z₂-z₃-(gaps Ω P Q R:ℂ) • Ω+z₄),fun x a hx hp => ?_⟩
  dsimp only at ha hb hc hd
  rw [head,rail,ha x a hx hp,hb x a hx hp,hc x a hx hp,hd x a hx hp,hx]
  simp only [inner_smul_left,inner_add_left,inner_sub_left,Nest.weight hp hx,
    Complex.conj_ofReal,mul_one,Complex.re_ofReal_mul,Complex.add_re,Complex.sub_re,Complex.ofReal_re]
  ring

theorem weighted (w : Vacuum Ω) (l : Ladder P Q R Ω)
    (h : Paid Ω P Q R) (hl : R ≤ B) (hi : M ∅ ≤ P) (ho : Apart (M ∅) Q)
    (he : Approximable (M ∅)) (k : Rail.Prices P Q R Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) (hu : U Ω = Ω) (hb : conjugate U B = B)
    (hp : conjugate U P = P) (hq : conjugate U Q = Q) (hr : conjugate U R = R)
    (hm : conjugate U (M ∅) = M ∅) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {β : Type} [Fintype β] {x z : β → H} (c : β → ℝ),
      (∀ i, Quarter.Pairs u v (x i) (z i) 1) → (∀ i, ‖x i‖ = 1) →
      |∑ i, c i * head P Q R M (x i) Ω| ≤ C * ‖Scalar.center Ω U (Signal.total c z)‖ := by
  obtain ⟨y,hy⟩ := vector w l h hl hi ho he k u v
  refine ⟨‖y‖,norm_nonneg _,?_⟩
  intro β inst x z c ha hx
  have hh := Signal.centered (F := fun x => head P Q R M x Ω) c ha hx w.unit hu hb hy
    (fun i => fixed hu hp hq hr hm _ (hx i))
  simp only [vacuum w.unit,sub_zero] at hh
  rw [hh]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head
end
