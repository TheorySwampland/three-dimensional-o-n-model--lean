module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Fold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Menu
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Margin
import Mathlib.Tactic.Linarith

/-! On the middle of a vacant stretch, use the full high projection
in one pass. Intermediate factors only occur at occupied stretches
or within the two fixed margins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network.Flow Network.Flow.Slot Finset
open scoped Classical

variable {κ H U A : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype A]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {m r a c : ℕ} {Ω : Type*}
    {P : High.Panel h p H U} {Z : Tests Ω A (Mass F u) m} {ρ K : ℝ}

def Served (P : High.Panel h p H U) (Z : Tests Ω A (Mass F u) m)
    (r : ℕ) (K : ℝ) (a c : ℕ) :=
  ∃ (M : Menu A m r P.Q) (T : Mass F u →L[ℝ] Mass F u), ‖M.J‖ ≤ K ∧
    ‖T - P.lift (c-a)‖ ≤ ((P.a*γ)⁻¹)^(c-a) ∧
    (∀ ω x, Z.read ω a x = Z.read ω c (T x)) ∧
    ∀ ω y, ∑ w, Z.row ω w * M.probe w y = Z.read ω c (T (M.J y))

theorem Served.available (hs : Served P Z r K a c) (hρ : P.a*γ = ρ) (hac : a ≤ c) :
    Available Z r (fun j => ρ^j) a c ((P.gain + 1) * (1+K*‖P.Q‖)) := by
  obtain ⟨M,T,hM,hT,he,hf⟩ := hs
  refine ⟨M.pass 1 T 1,fun ω => M.exact_pass _ _ _ _ _ _ (he ω) (hf ω),?_⟩
  intro x
  have hp : 0 < ρ := hρ ▸ mul_pos P.positive h.radius
  have ht := P.high (c-a) (M.cut x) (M.vanish _)
  have hd := (T-P.lift (c-a)).le_of_opNorm_le hT (M.cut x)
  rw [_root_.sub_apply] at hd
  have ht' := (norm_le_norm_sub_add (T (M.cut x)) _).trans (add_le_add hd ht)
  rw [hρ,← add_mul,← one_add_mul,add_comm 1] at ht'
  have hm := (M.bound x).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hM (norm_nonneg _))) (norm_nonneg _))
  have hg : 0 ≤ P.gain := norm_nonneg _
  change ρ^c * ‖T (M.cut x)‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (ht'.trans (mul_le_mul_of_nonneg_left hm (by positivity)))
    (by positivity : 0 ≤ ρ^c)).trans_eq ?_
  rw [show ρ^c = ρ^a * ρ^(c-a) by rw [← pow_add,Nat.add_sub_of_le hac],inv_pow]
  field_simp

variable {I : Type} {R : Finset I} {M N : ℕ} {f : I → ℕ}

theorem Margin.empty (hs : Margin f N R a c ∅) {l v : ℕ}
    (hal : a ≤ l) (hvc : v ≤ c) (hl : l ≤ N) : Margin f N R l v ∅ := by
  refine ⟨empty_subset _,fun i hi => ?_⟩
  rcases hs.apart i hi with e|e|e|e
  · exact .inl (by omega)
  · exact .inr (.inl (by omega))
  · exact (notMem_empty i e).elim
  exact .inr (.inr (.inr (by omega)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
