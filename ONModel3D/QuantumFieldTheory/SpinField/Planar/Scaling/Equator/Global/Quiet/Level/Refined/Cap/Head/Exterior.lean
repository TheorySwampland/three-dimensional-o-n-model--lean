module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Factor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Pass from matrix factors to the complete exterior reading at a paired state. -/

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

theorem Nested.complete (h : Nested P Q B Ω) (w : Vacuum Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) :
    ∃ C, Represents u v (fun x => exterior P Q x Ω) C := by
  obtain ⟨C,hC⟩ := h.factor w u v
  obtain ⟨S,hS⟩ := h.inner
  refine ⟨C,Match.limit (fun n => hC (hS.factor n) (hS.subset n)) ?_⟩
  intro x a hx hp
  let : Nontrivial H := ⟨Ω,0,norm_ne_zero_iff.mp (w.unit.trans_ne one_ne_zero)⟩
  have hu := (Transfer.admissible (hp.square le_rfl le_rfl) w.unit hx (by positivity)).mono
    w.unit h.outer
  have hd : Apart P Q.commutant := (show Apart Q.commutant P from anti h.inside).symm
  have hi : FiniteInfo x P Q.commutant := by
    refine FiniteInfo.swap (UniqueCFT.Entropy.Pulse.Short.finite_of_matrices
      (C := C*‖a‖) hx h.inner hd ?_) hx hd.symm
    intro F hf hF
    obtain ⟨z,hz,he⟩ := hC hf hF
    have hv := (Complex.abs_re_le_norm ⟪z,a⟫_ℂ).trans ((norm_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
    rw [← he _ _ hx hp] at hv
    simp only [exterior,Read.Mix.value_unit hx] at hv
    linarith only [abs_le.mp hv,Corner.Mix.reading_nonneg F x w.unit,
      Corner.Mix.reading_mono hu w.unit (truncateRail_le Q F)]
  apply Form.exterior_limit hS h.inside w.unit
  refine ⟨hu,fun _ => ?_⟩
  rw [Read.Mix.direction_unit hx]
  exact hi

theorem empty (w : Vacuum Ω) (l : Ladder P Q R Ω)
    (h : Paid Ω P Q R) (hl : R ≤ B) (hi : M ∅ ≤ P) (ho : Apart (M ∅) Q)
    (he : Approximable (M ∅)) (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) :
    ∃ C, Represents u v (fun x => Corner.Mix.reading (M ∅) x Ω) C := by
  have hh := hi.trans (l.first.trans (l.last.trans hl))
  refine ⟨_,Match.extend (m := 1) (C := 2) u v ?_ w.unit ?_ (by norm_num) ?_⟩
  · constructor
    · intro x _ a ha; exact Corner.Mix.reading_smul _ _ _ ha
    intro x y a b hx hy ha hb e
    have hr {z} (hz : Blend.Prepared B Ω z) :=
      l.ready w h (Window.localize hz hl)
    exact Local.empty_sum l w.unit hi ho he (e.mono hl) (hr hx) (hr hy) (hr ha) (hr hb)
  · intro s hs Y hy hn hx
    have hr := Blend.read_bound w.unit (anti hh hy) hn hx
    rw [abs_of_nonneg hr.1,pow_one]
    exact hr.2
  intro x z b hx hz hp ht
  exact Transfer.reading w.unit hx hz hp ht hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head
end
