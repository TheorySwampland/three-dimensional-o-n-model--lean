module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Tuning
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Complement

/-! For every pair of ordinary point words one envelope controls all the physical marked returns on the whole class. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade

open Cut (Label label blank Combination)
open Critical (Spacing)
open Critical.Interaction (Kernel)
open Mark (word view)
open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical
  (Hall point labels point_pair Data unit_inv)
open Stress.Insertion.Radial (energy flow_vector vector_eq_state)
open Letter.Period.Magnetic.Short (lens)
open scoped Classical RealInnerProductSpace

variable {κ : Type} {F : Frame κ} {K : Kernel 2} {Q : FieldLaw 2} {δ : ℝ}

open Mark (Book gram panel moment)
open Slot (Room Placement ValidLocal)
open Mark.Book (Remote)

variable [Fintype κ] {o : F.Tables} {t : Gain F o} {b : Book κ}
    {η : Wide} {u γ C A Δ : ℝ} {w O : Family}

namespace Sample

local notation "S" => Sample t b η C A Δ

theorem first (h : Room F u η γ) (he : F.ends = b.ends) (hC : 0 ≤ C)
    (place : Placement F u)
    (hw : ValidLocal F u (Slot.shrinkBy (lens F.ratio 1) w)) (hp : Plain w)
    (hO : Remote F O) (hq : Plain O) :
    Decays t.rate fun (p : S) n => reading O p n (word ℝ w) := by
  have hm : ∀ p : S, p.chain.T (word ℝ w) =
      word ℝ (Slot.shrinkBy (lens F.ratio 1) w) := fun _ => Mark.move_word ℝ _ _
  refine Decays.extend t.rate_pos ?_ ?_
  · simp only [reading,LinearMap.comp_apply,Mark.Chain.marked,Renew.marked,pow_zero,mul_one,hm]
    exact unmarked h hw (Mark.plain_scale _ hp) hO hq
  have hk (p : S) (n : ℕ) : reading O p (n+1) (word ℝ w) =
      reading O p n (p.chain.rest (word ℝ (Slot.shrinkBy (lens F.ratio 1) w))) := by
    simp only [reading,LinearMap.comp_apply,Mark.Chain.marked,Renew.marked,pow_succ,
      mul_apply_eq_comp,hm]
  simp only [hk]
  exact complement h he hC place hw (Mark.plain_scale _ hp) hO hq

def value (q : Layout F) (x y : Label) (p : S) (n : ℕ) :=
  ⟪point p.K p.δ x,(q.scene p.K p.δ).chain n (point p.K p.δ y)⟫

theorem conversion (hB : 1 < F.ratio.val) (q : Layout F) (x y : Label)
    (τ σ : Spacing) (p : S) (n : ℕ) :
    reading (reverse x τ) p n (word ℝ (direct y σ)) =
      (reflected p.δ x τ * mass p.δ y σ) * value q x y p n := by
  have h := q.propagate p.data hB p.right (tracks_direct p.data hB y σ) n
  refine (h.view_eq x τ).trans ?_
  rw [map_smul,real_inner_smul_right,mul_assoc]
  rfl

theorem decays (h : Room F u η γ) (he : F.ends = b.ends) (hC : 0 ≤ C)
    (place : Placement F u) (hB : 1 < F.ratio.val) (q : Layout F) (x y : Label) :
    Decays t.rate (value (t := t) (b := b) (η := η) (C := C) (A := A) (Δ := Δ) q x y) := by
  obtain ⟨τ,hτ⟩ := outside_unit F x
  obtain ⟨σ,hσ⟩ := small_unit h.fit h.lower y
  have hv := first (t := t) (A := A) (Δ := Δ) h he hC place hσ
    (fun _ => rfl) hτ (fun _ => rfl)
  have hc : Continuous fun d => (reflected d x τ * mass d y σ)⁻¹ :=
    ((reflected_continuous _ _).mul (mass_continuous _ _)).inv₀
      fun d => (mul_pos (reflected_pos d x τ) (mass_pos d y σ)).ne'
  have hm := Decays.mul (Limited.interval (fun p : S => p.close) hc) hv
  have hi (p : S) : reflected p.δ x τ * mass p.δ y σ ≠ 0 :=
    (mul_pos (reflected_pos _ _ _) (mass_pos _ _ _)).ne'
  simpa only [conversion hB q,inv_mul_cancel_left₀ (hi _)] using hm

end Sample

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade
end
