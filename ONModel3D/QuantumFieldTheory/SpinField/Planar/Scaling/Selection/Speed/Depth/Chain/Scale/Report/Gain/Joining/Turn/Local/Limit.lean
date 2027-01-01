module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Local.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Fiber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Closed

/-! Pass the moving support condition to the limit and to a chosen coordinate in the common analytic family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local

open Filter Acceleration
open scoped Topology
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {N : ℕ}
    {d : Data E W} {init : W → E} {step : ℕ → E → E}
    {P : ℕ → AddSubgroup E} {Q : ℕ → AddSubgroup W} {x : State E W}

open Acceleration.Scalar

theorem Moving.result {ρ θ a : ℝ} (h : Moving d N P Q)
    (hi : ∀ y ∈ Q 0, init y ∈ P 0) (hl : ∀ j < N, ∀ z ∈ P j, step j z ∈ P (j+1))
    (hP : ∀ j ≤ N, IsClosed (P j : Set E)) (hQ : ∀ j ≤ N, IsClosed (Q j : Set W))
    (hx : Solution d init step (stop N) ρ θ a x) : Within N P Q x := by
  have hf := h.iter hi hl
  refine ⟨Sustains.limit (hQ 0 (Nat.zero_le _)) (fun i => (hf i).start)
    (fun i => (hx.error i).start) (halves a),?_,?_⟩
  · intro j hj
    refine Sustains.limit (hQ j hj) (fun i => (hf i).low j hj)
      (fun i => (hx.error i).low j) ?_
    simpa only [zero_mul,mul_zero] using ((halves a).mul_const (θ^j)).const_mul ρ
  intro j hj
  refine Sustains.limit (hP j hj) (fun i => (hf i).high j hj)
    (fun i => (hx.error i).high j) ?_
  simpa only [zero_mul] using (halves a).mul_const (θ^j)

theorem Moving.atIndex {ι : Type} (h : Moving d N P Q) (i : ι) :
    Moving (indexed d ι) N (fun j => Scalar.atIndex i (P j)) (fun j => Scalar.atIndex i (Q j)) where
  read j hj x := h.read j hj (x i)
  insert j hj x := h.insert j hj (x i)
  forward j hj x := h.forward j hj (x i)
  back j hj x := h.back j hj (x i)
  menu x := h.menu (x i)

theorem Moving.complex (h : Moving d N P Q) :
    Moving (tower d) N (fun j => image (P j)) (fun j => image (Q j)) := by
  constructor
  · rintro j hj _ ⟨x,hx,rfl⟩
    exact ⟨_,h.read j hj x hx,(extend_embed _ _).symm⟩
  · rintro j hj _ ⟨x,hx,rfl⟩
    exact ⟨_,h.insert j hj x hx,(extend_embed _ _).symm⟩
  · rintro j hj _ ⟨x,hx,rfl⟩
    refine ⟨_,h.forward j hj x hx,?_⟩
    change _ = extend (d.A j) (extend (d.S j) (embed W x))
    rw [extend_embed,extend_embed]
  · rintro j hj _ ⟨x,hx,rfl⟩
    exact ⟨_,h.back j hj x hx,(extend_embed _ _).symm⟩
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨_,h.menu x hx,(extend_embed _ _).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw.Local
end
