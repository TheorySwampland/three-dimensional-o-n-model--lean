module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.PrimaryGram

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial

/-! Lowering an arbitrary band vector produces a vector in the band one
unit lower. The construction uses a bounded compression at one fixed
interior radius on a backward orbit. No eigenbasis is required. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

/-- Weak action on the full dense space of finite magnetic words. -/
def Lowers (i : Fin 3) (x y : Space G Δ) : Prop :=
  ∀ f : Raw, ⟪y,lift G Δ f⟫_ℝ = ⟪x,P₀ G Δ i f⟫_ℝ

theorem Lowers.unique {z : Space G Δ} (hy : Lowers i x y) (hz : Lowers i x z) :
    y = z :=
  inner_lift_ext fun f => (hy f).trans (hz f).symm

theorem Lowers.vector (h : Lowers i x y) (a : Word) :
    ⟪y,Radial.vector G Δ a⟫_ℝ = ⟪x,Word.P G Δ i a⟫_ℝ := by
  have he := h (raw a)
  rw [P₀,lin_raw] at he
  exact he

theorem Lowers.flow (h : Lowers i x y) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (ht : UnitRadius t) :
    Lowers i (Radial.flow G Δ t x) (t • Radial.flow G Δ t y) := by
  intro f
  rw [real_inner_smul_left,flow_symm hc hb ht,flow_lift hc hb ht,
    ← lift_shrink G Δ ht,h,flow_symm hc hb ht,flow_P hc hb ht,real_inner_smul_right]

theorem Lowers.eigen (h : Lowers i x y) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hx : Eigen G Δ d x) :
    Eigen G Δ (d-1) y := by
  intro t ht
  apply inner_lift_ext
  intro f
  apply mul_left_cancel₀ ht.1.ne'
  have he := h.flow hc hb ht f
  rw [real_inner_smul_left,hx t ht,real_inner_smul_left,← h] at he
  have hp : t * t^(d-1) = t^d := by
    calc
      t * t^(d-1) = t^((1:ℝ)+(d-1)) := by rw [Real.rpow_add ht.1,Real.rpow_one]
      _ = t^d := by ring_nf
  rw [he,real_inner_smul_left,← mul_assoc,hp]

theorem band_lowers (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) (i : Fin 3) :
    ∃ y ∈ Band G Δ (p-1), Lowers i x y := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨r,hr⟩ := exists_regular
  let L := lowered G Δ hr.radius i
  have hl (s : ℝ) (hs : UnitRadius s) : Lowers i (u s) (L (u (r*s))) := by
    intro f
    unfold L
    rw [lowered_adjoint hc hb (transverse_bound hc hb) hr]
    change ⟪flow G Δ r (u (r*s)),_⟫_ℝ = _
    rw [hu.agrees r s hr.radius hs]
  let v (s : ℝ) := s • L (u (r*s))
  refine ⟨v 1,⟨v,⟨?_,‖L‖ * ‖u 1‖ * r^(-p),?_⟩,rfl⟩,?_⟩
  · intro s t hs ht
    have he := (hl _ (hs.mul ht)).flow hc hb hs
    rw [hu.agrees _ _ hs ht] at he
    have he' := he.unique (hl _ ht)
    unfold v
    rw [map_smul,mul_smul,smul_comm s t,he']
  · intro s hs
    unfold v
    rw [norm_smul_of_nonneg hs.1.le]
    refine (mul_le_mul_of_nonneg_left ((L.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hu.sharp hc hb (hr.radius.mul hs))
        (norm_nonneg _))) hs.1.le).trans_eq ?_
    rw [Real.mul_rpow hr.radius.1.le hs.1.le,
      show -(p-1) = 1 + -p by ring,Real.rpow_add hs.1,Real.rpow_one]
    ring
  · unfold v
    rw [one_smul]
    exact hl _ unit_one

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
