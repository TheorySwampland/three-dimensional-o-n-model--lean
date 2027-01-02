module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Reverse.Comparison

/-! Exchange the marked measurements by linearity on the actual span of exterior words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround

open Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Reverse (Outside product)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {c : Point 2} {r d b : ℝ}
    {n m : ℕ} {x y : Mark.Space ℝ} {u : Fin n → Leg} {w : Network.Flow.Family}

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {s : Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l s η C A Δ)
    (v : Lens.View F c r)

open Reverse (into opposite)

def contact (x y : Mark.Space ℝ) :=
  p.L (into v Lens.equator true x * into v Lens.equator false y)

theorem contact_word {a : Fin m → Leg} (hu : ∀ i, Outside c r (u i))
    (ha : ∀ i, Outside c r (a i)) :
    contact p v (product u) (product a) = p.L (product u * product (opposite c r ∘ a)) :=
  Reverse.compare p v Lens.equator_norm (show Lens.equator 3 = 0 from rfl) hu ha

theorem first (hx : x ∈ supported c r) (hu : ∀ i, Outside c r (u i)) :
    contact p v x (product u) = p.L (x * product (opposite c r ∘ u)) := by
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨_,a,ha,rfl⟩ := ht
    exact contact_word p v ha hu
  | zero => simp only [contact,map_zero,zero_mul]
  | add a b _ _ ha hb =>
    simp only [contact,map_add,add_mul] at ha hb ⊢
    rw [ha,hb]
  | smul t a _ ha =>
    simp only [contact,map_smul,smul_mul_assoc] at ha ⊢
    rw [ha]

theorem swap (hx : x ∈ supported c r) (hy : y ∈ supported c r) :
    contact p v x y = contact p v y x := by
  induction hx using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨_,a,ha,rfl⟩ := ht
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_,u,hu,rfl⟩ := hz
      rw [contact_word p v ha hu,contact_word p v hu ha,reverse p v.pos ha hu]
    | zero => simp only [contact,map_zero,zero_mul,mul_zero]
    | add a b _ _ ha hb =>
      simp only [contact,map_add,add_mul,mul_add] at ha hb ⊢
      rw [ha,hb]
    | smul t a _ ha =>
      simp only [contact,map_smul,smul_mul_assoc,mul_smul_comm] at ha ⊢
      rw [ha]
  | zero => simp only [contact,map_zero,zero_mul,mul_zero]
  | add a b _ _ ha hb =>
    simp only [contact,map_add,add_mul,mul_add] at ha hb ⊢
    rw [ha,hb]
  | smul t a _ ha =>
    simp only [contact,map_smul,smul_mul_assoc,mul_smul_comm] at ha ⊢
    rw [ha]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Surround
end
