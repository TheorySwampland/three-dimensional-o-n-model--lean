module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Signal
import Mathlib.Tactic.Linarith

/-! Use the same pair of odd letter readings for all smooth probes.
The radial projection theorem identifies their physical means in L². -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band

open Critical Filter MeasureTheory Reference Stress
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (place)
open Speed.Depth.Radial.Magnetic.Spin
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Fusion.Odd (Full)
open Stress.Fixed.Construction.Mesh.Root (embed)
open QFTInfra.Foundation (Point)
open scoped Classical Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m n L : ℕ} {v : Model Q Δ m A}
    {ι : Type} [Fintype ι] {l : ι → Fin 2} {f : ι → RealTest}

private theorem box_width (n : ℕ) (hc : ∀ i, HasCompactSupport ⇑(f i)) :
    ∃ L : ℕ, 2*n < L ∧ ∀ i, tsupport ⇑(f i) ⊆ {x | ‖x‖ ≤ (L:ℝ)/4} := by
  have h : IsCompact (⋃ i, tsupport ⇑(f i)) := isCompact_iUnion (fun i => hc i)
  obtain ⟨R,hR⟩ := h.isBounded.exists_norm_le
  obtain ⟨K,hK⟩ := exists_nat_gt (4*R)
  refine ⟨2*n+K+1,by omega,fun i x hx => ?_⟩
  have hu : (K:ℝ) ≤ (↑(2*n+K+1 : ℕ):ℝ) := by exact_mod_cast (show K ≤ 2*n+K+1 by omega)
  exact (hR x (Set.mem_iUnion.mpr ⟨i,hx⟩)).trans (by linarith)

theorem build (hi : Low.Inner v) (hf : Full (normalizedKernel Q) Δ)
    (hΔ : 0 < Δ) (hΔ' : Δ < 1) (l : ι → Fin 2) (hc : ∀ i, HasCompactSupport ⇑(f i)) :
    Nonempty (Signal v l f) := by
  obtain ⟨n,g,hg,hz⟩ := frame v hi (by linarith)
  obtain ⟨ho,_⟩ := hg v rfl
  obtain ⟨L,hL,hfL⟩ := box_width n hc
  have hL' : 0 < L := by omega
  obtain ⟨ψ,hn,hm,hψ,h₀,hu,hb,hp⟩ := Unity.exists_bump hL'
  let c := (∫ x, ψ x) / (Model.ball n).val^Δ
  let u (i) := c • f i
  let Y (i : ι) := (v.cylinder (g (l i))).vector v.system
  have hr : (Model.ball n).val ≤ 16*(L:ℝ) := by
    have h : 2*(n:ℝ)+1 ≤ L := by exact_mod_cast (show 2*n+1 ≤ L from hL)
    change 2*((n:ℝ)+1) ≤ _
    linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨⟨n,L,hL,(fun i => contribution (g (l i)) Δ L (u i)),
    (fun i => weighed v.system (Y i).val L (weights (u i) L)),?_,
    (fun i => contribution_mean v (g (l i)) L (u i)),
    (fun i => contribution_error (g (l i)) hΔ' L (u i)),?_⟩⟩
  · intro i N j h
    apply subset_closure
    change f i (Unity.center L N j) ≠ 0
    intro h'
    apply h
    have hw : Speed.Depth.Radial.Magnetic.Spin.weights (u i) L N j = 0 := by
      change c * f i (Unity.center L N j) = 0
      rw [h',mul_zero]
    rw [contribution,hw,zero_smul,smul_zero]
  · intro i
    have hh := projected v.system v.orthogonal hf hΔ' le_rfl hΔ (Y i) (l i)
      (ho _) (hz _) hL' hr hn hm hψ h₀ hu hb hp (hfL i)
    simpa only [sub_self,Real.rpow_zero,one_smul,ite_true] using hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band
end
