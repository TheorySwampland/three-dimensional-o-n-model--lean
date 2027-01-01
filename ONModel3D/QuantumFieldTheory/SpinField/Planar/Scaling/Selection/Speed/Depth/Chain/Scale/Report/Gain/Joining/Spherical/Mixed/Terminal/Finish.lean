module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Pays
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Outside
import Mathlib.Tactic.Positivity

/-! Absorb the number of alternatives into the selected scalar.
The remaining cost is additive over a fixed finite template. -/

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

variable {ι : Type} {I : Finset ι} {P : ι → Item → Prop} {f : ι → Space J}
    {p : ι → ℝ}

local notation "T" => Ticket b L D F χ C a

theorem Ticket.zero (hf : Fit F) (hc : Rate χ C a) (hr : 0 ≤ r) :
    T U r 0 := by
  have h := (Ticket.nil b L D hf hc U).smul hc (0 : J)
  rw [zero_smul,map_zero,norm_zero,zero_mul] at h
  exact h.mono hr (fun _ => id)

variable [NormedSpace ℝ E]

omit [Fintype κ] [Algebra ℝ J] in
theorem norm_natural (m : ℕ) (y : J) : ‖χ (m • y)‖ = m * ‖χ y‖ := by
  rw [map_nsmul,← Nat.cast_smul_eq_nsmul ℝ,norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)]

theorem Ticket.multiple (h : T U r x) (n : ℕ) : T U (n*r) (n • x) := by
  obtain ⟨d,w,hl,ht,hu,hx,hr⟩ := h
  refine ⟨n • d,w,hl,ht,hu,?_,?_⟩
  · rw [smul_assoc]
    intro z
    rw [mul_smul_comm,mul_smul_comm,map_nsmul,map_nsmul,hx z]
  rw [norm_natural,mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

theorem Pays.sum (hf : Fit F) (hc : Rate χ C a) (hr : 0 ≤ r)
    (ht : ∀ i ∈ I, Pays b L D F χ C a U r (f i)) :
    Pays b L D F χ C a U ((I.card:ℝ)*r) (∑ i ∈ I, f i) := by
  by_cases hi : I.Nonempty
  · intro O
    obtain ⟨j,hj,hm⟩ := I.exists_max_image (fun i => ‖χ (O (f i))‖) hi
    obtain ⟨y,hy,he⟩ := ht j hj O
    rw [one_mul] at he
    refine ⟨_,hy.multiple I.card,?_⟩
    rw [map_sum,map_sum,map_nsmul,norm_natural,one_mul]
    refine (norm_sum_le _ _).trans ?_
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := I) (fun i hi => (hm i hi).trans he)
  rw [not_nonempty_iff_eq_empty.mp hi,sum_empty]
  exact (Ticket.zero hf hc (by positivity)).pays

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end

/-! Close the selected ordinary family with the same measured
coefficient. Its Euclidean gap is only charged on closing. -/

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

open Real (exp)
variable {G η K : ℝ}
local notation "T" => Ticket b L D F χ C a

def Estimate (b : Book κ) (L : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (F : Frame κ) (χ : J →+ E) (C a M η : ℝ) (U : Item → Prop) :=
  ∀ w : Family, Legal F.protect F.ratio.val w.2 → F.Tuned w → All U w →
    ‖χ (L (b.state L D F w))‖ ≤ fee C a w * (M*exp (η*gaps w.2 (breadth F.ratio.val w.2)))

theorem Ticket.finish (h : T U r x) (hc : Rate χ C a)
    (ha : Estimate b L D F χ C a H η V) (hh : 0 ≤ H) (he : 0 ≤ η)
    (hu : ∀ i, U i → V i)
    (hg : ∀ w : Family, All U w → gaps w.2 (breadth F.ratio.val w.2) ≤ G) :
    ‖χ (L x)‖ ≤ r * (H*exp (η*G)) := by
  obtain ⟨d,w,hl,ht,hw,hx,hr⟩ := h
  rw [hx.finish,map_smul,smul_eq_mul]
  have hb := ha w hl ht (fun i => hu _ (hw i))
  have hd := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hg _ hw) he)
  refine (hc.mul ..).trans ((mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd hh)
      (hc.fee_pos _).le)) (norm_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hr (mul_nonneg hh (Real.exp_pos _).le)

theorem Pays.finish (h : Pays b L D F χ C a U r x) (hc : Rate χ C a)
    (ha : Estimate b L D F χ C a H η V) (hh : 0 ≤ H) (he : 0 ≤ η)
    (hu : ∀ i, U i → V i)
    (hg : ∀ w : Family, All U w → gaps w.2 (breadth F.ratio.val w.2) ≤ G) :
    ‖χ (L x)‖ ≤ r * (H*exp (η*G)) := by
  obtain ⟨y,hy,hl⟩ := h L
  rw [one_mul] at hl
  exact hl.trans (hy.finish hc ha hh he hu hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal
end
