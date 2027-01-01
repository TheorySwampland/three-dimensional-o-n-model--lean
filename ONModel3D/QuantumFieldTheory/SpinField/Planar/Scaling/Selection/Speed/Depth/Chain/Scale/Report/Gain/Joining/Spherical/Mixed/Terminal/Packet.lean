module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Fee
import Mathlib.Tactic.Positivity

/-! A terminal state consists of a scalar and a single ordinary
legal family. The scalar includes all already evaluated inner
charts. The exterior comparison only needs the remaining family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {x y : Space J}
    {C H a r s : ℝ} {v w : Family} {U V W : Item → Prop}

variable [Fintype κ] [Algebra ℝ J]

def Ticket (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ) (χ : J →+ E) (C a : ℝ) (U : Item → Prop) (r : ℝ) (x : Space J) : Prop :=
  ∃ d : J, ∃ w : Family, Legal F.protect F.ratio.val w.2 ∧ F.Tuned w ∧ All U w ∧
    Same L x (d • b.state L D F w) ∧ ‖χ d‖ * fee C a w ≤ r

theorem Ticket.mono (h : Ticket b L D F χ C a U r x) (hr : r ≤ s)
    (hu : ∀ i, U i → V i) : Ticket b L D F χ C a V s x := by
  obtain ⟨d,w,hw,ht,h₁,h₂,h₃⟩ := h
  exact ⟨d,w,hw,ht,fun i => hu _ (h₁ i),h₂,h₃.trans hr⟩

theorem Ticket.smul (h : Ticket b L D F χ C a U r x) (hc : Rate χ C a) (z : J) :
    Ticket b L D F χ C a U (‖χ z‖ * r) (z • x) := by
  obtain ⟨d,w,hw,ht,h₁,h₂,h₃⟩ := h
  refine ⟨z*d,w,hw,ht,h₁,?_,?_⟩
  · rw [mul_smul]
    exact h₂.smul z
  refine (mul_le_mul_of_nonneg_right (hc.mul _ _) (hc.fee_pos w).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h₃ (norm_nonneg _)

theorem Ticket.mul (hv : Ticket b L D F χ C a U r x) (hw : Ticket b L D F χ C a V s y)
    (hf : Fit F) (hc : Rate χ C a) (he : ∀ i j, U i → V j → Apart F.protect F.ratio.val i j)
    (h₁ : ∀ i, U i → W i) (h₂ : ∀ i, V i → W i) :
    Ticket b L D F χ C a W (r*s) (x*y) := by
  obtain ⟨d,v,hl,ht,hu,hx,hr⟩ := hv
  obtain ⟨e,w,hl',ht',hv',hy,hs⟩ := hw
  have hp : Separate F v w := fun i j => he _ _ (hu i) (hv' j)
  refine ⟨d*e,Flow.join v w,hp.legal hl hl',Slot.tuned_join F ht ht',hu.join hv' h₁ h₂,?_,?_⟩
  · rw [combine b L D hf hl hl' hp,mul_smul,← mul_smul_comm,← smul_mul_assoc]
    exact hx.mul hy
  refine (mul_le_mul_of_nonneg_right (hc.mul _ _) (hc.fee_pos _).le).trans ?_
  rw [fee_join,mul_mul_mul_comm]
  exact mul_le_mul hr hs (mul_nonneg (norm_nonneg _) (hc.fee_pos _).le)
    ((mul_nonneg (norm_nonneg _) (hc.fee_pos _).le).trans hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Open a ring without changing the ledger of other charges. The
whole ring, including one with no remaining marks, costs at most
one ordinary item. -/

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal

open Finset Network.Flow Network.Flow.Mark
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open scoped Classical

open Network
open Speed.Depth.Radial.Magnetic.Word
variable {κ J E : Type} [CommRing J] [SeminormedAddCommGroup E]
    {χ : J →+ E} {F : Frame κ} {b : Book κ}
    {L : Space J →ₗ[J] J} {D : Module.End J (κ → J)} {x y : Space J}
    {C H a r s : ℝ} {v w : Family} {U V W : Item → Prop}

variable [Fintype κ] [Algebra ℝ J]

open QFTInfra.Foundation (radius)

theorem Ticket.packet (h : Ticket b L D F χ C a U r x) (hf : Fit F)
    (hc : Rate χ C a) {q : Sphere} (hq : OnGrid F q) (n : ℕ)
    (hs : ∀ i, U i → radius (i.center-q.1)+F.protect*i.last F.ratio.val < q.2.val/F.protect)
    (h₁ : All V (ring q n)) (h₂ : ∀ i, U i → V i) :
    Ticket b L D F χ C a V (C*a^n*r) (b.packet L D F.ratio q x n) := by
  obtain ⟨d,w,hl,ht,hu,hx,hr⟩ := h
  have he : Fits F q w := fun i => hs _ (hu i)
  refine ⟨d,Flow.join (ring q n) w,he.legal hl n,Slot.tuned_join F (hq.ring n) ht,
    h₁.join hu (fun _ => id) h₂,?_,?_⟩
  · rw [wrap b L D hf hl he,← packet_apply,← packet_apply,← map_smul,packet_apply,packet_apply]
    exact hx.packet b D F.ratio q n
  rw [fee_join,mul_left_comm]
  exact mul_le_mul (hc.ring q n) hr (mul_nonneg (norm_nonneg _) (hc.fee_pos _).le)
    ((hc.fee_pos _).le.trans (hc.ring q n))

theorem Ticket.nil (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (hf : Fit F) (hc : Rate χ C a) (U : Item → Prop) :
    Ticket b L D F χ C a U 1 1 := by
  let w := ring Frame.unit 0
  have hl : Legal F.protect F.ratio.val w.2 := legal_ring ..
  have ht : Plain w := fun i => Fin.elim0 i
  refine ⟨1,w,hl,fun i => Fin.elim0 i,fun i => Fin.elim0 i,?_,?_⟩
  · rw [one_smul,b.plain L D hf hl ht,word]
    have : IsEmpty (Fin w.1) := inferInstanceAs (IsEmpty (Fin 0))
    rw [prod_of_isEmpty (ι := Fin w.1)]
    exact Same.refl _ _
  rw [fee,count_ring,pow_zero,mul_one,show w.1 = 0 from rfl,pow_zero,mul_one]
  exact hc.unit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
