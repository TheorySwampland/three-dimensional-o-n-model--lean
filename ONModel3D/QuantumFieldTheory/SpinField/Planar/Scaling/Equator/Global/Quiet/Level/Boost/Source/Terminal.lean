module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Source.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Tangent.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Separate.Operator
import Mathlib.Tactic.Linarith

/-! A terminal trace factor at angle π is represented by the
reflected initial operator. The preceding factors are strictly
below π, so they converge by interior interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source

open Filter Set Real Perturb
open UniqueCFT.Modular
open scoped Topology InnerProductSpace ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω : H} {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}
    {α β δ a b : ℝ} {n i : ℕ}

local notation "S₀" => standard h h'
local notation "J₀" => modularConjugation S₀
local notation "U₀" => (fun t => LinearIsometryEquiv.toLinearIsometry (unitary S₀ t))

open Critical MeasureTheory
open Recovery.Plane (space project vacuum)
variable {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {X : ℕ → Field 2 → ℝ} (hX : ∀ i, TraceAction M j b (X i))
    (hj : j (vacuum Q) = Ω) (ha : AngleReach j (standard h h') ht)
    {V : ℕ → ℕ → ℂ → H →L[ℂ] H} (hV : ∀ i, Smooth h h' (hX i).op b (fun k => V k i))

variable {l : List (ℝ × ℕ)}

theorem first (i : ℕ) : traceWord (c := fun _ => b) hX ((0,i)::l) =
    (hX i).op (traceWord (c := fun _ => b) hX l) := by
  refine ((hX i).op_apply _ _ ?_).symm
  filter_upwards [lift_ae (angleProduct_mem hX ((0,i)::l)),lift_ae (angleProduct_mem hX l)]
    with w h₁ h₂
  rw [h₁,h₂,angleProduct_cons,tiltField_zero,Complex.ofReal_mul]

include hj ha

theorem last (i : ℕ) : traceWord (c := fun _ => b) hX (l ++ [(π,i)]) =
    (J₀).push (hX i).op (traceWord (c := fun _ => b) hX l) := by
  obtain ⟨B,hB,_,_,hb⟩ := (hX i).upper.operator
  have he := Tangent.edge (hX i) hj ha ((hX i).op_apply) hb
  rw [Tangent.reflect (hX i).op_mem (hX i).op_self hB he]
  refine (hb _ _ ?_).symm
  filter_upwards [lift_ae (angleProduct_mem hX (l ++ [(π,i)])),lift_ae (angleProduct_mem hX l)]
    with w h₁ h₂
  rw [h₁,h₂,angleProduct_append,Complex.ofReal_mul]
  rfl

include hV

theorem interior_limit (hl : Ordered l) (hlt : ∀ p ∈ l, p.1 < π) :
    Tendsto (fun k => orbitWord (V k) Ω l) atTop (𝓝 (traceWord (c := fun _ => b) hX l)) := by
  have hu : ‖Ω‖ ≤ 1 := by rw [← hj,j.norm_map,Recovery.Plane.norm_vacuum]
  refine (traceWords (c := fun _ => b) hX hj ha).tendsto hu
    (W := fun k => orbitWord (V k) Ω) (X := fun k i => V k i 0)
    (fun k => orbitWords (fun i => (hV i).orbit k) (fun i => (hV i).bound k))
    (fun k i => (hV i).bound k) (fun _ _ _ _ => orbitWord_cons ..)
    (fun i m _ => ?_) _ l rfl hl hlt
  rw [first]
  exact (hV i).strong _

theorem terminal (hd : 0 < δ) (hn : n*δ = π) :
    Tendsto (fun k => orbitWord (V k) Ω (trail δ n)) atTop
      (𝓝 (traceWord (c := fun _ => b) hX (trail δ n))) := by
  cases n with
  | zero => simp at hn; exact absurd hn pi_pos.ne
  | succ i =>
    let l := (trail δ i).map fun p => (p.1,p.2+1)
    have hl : trail δ (i+1) = l ++ [(π,0)] := by
      rw [Nat.cast_succ] at hn
      rw [trail_end,hn]
    have ho := trail_ordered hd.le hn.le
    rw [hl] at ho
    have ho' : Ordered l := ⟨fun _ hq => ho.1 _ (List.mem_append_left _ hq),
      (List.pairwise_append.mp ho.2).1⟩
    have hlt : ∀ p ∈ l, p.1 < π := by
      intro p hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      refine (trail_range hd.le hq).2.trans_lt ?_
      rw [Nat.cast_succ] at hn
      linarith
    rw [hl,last hX hj ha]
    refine (push_limit (hV 0) (interior_limit hX hj ha hV ho' hlt)).congr fun k => ?_
    rw [append_last (i := 0) (fun i => (hV i).orbit k) ((hV 0).self k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Source
end
