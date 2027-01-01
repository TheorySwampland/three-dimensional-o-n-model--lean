module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Price.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Relocate.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Mass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Move

/-! Transport a full conditional fee to a physical enclosing disk.
Only containment in that disk is used for the pulled-back state.
The fee itself is assigned to the three conjugated subalgebras. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price

open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (response)
open Refined.Blend (Affine Growth)
open Corner.Mix (reading reading_mono reading_nonneg)
open scoped InnerProductSpace ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M D A B : VonNeumannAlgebra H} {Ω : H} {δ C P : ℝ} {F : H → ℝ}


open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_mono conjugate_commutant mem_conjugate)
open Real (exp)
variable {V : Motion H} {R : VonNeumannAlgebra H} {x : H}

theorem approximable (V : Motion H) (h : Approximable M) : Approximable (conjugate V M) := by
  obtain ⟨_,hm⟩ := h
  exact ⟨_,hm.conjugate V⟩

theorem apart (V : Motion H) (h : Apart M D) : Apart (conjugate V M) (conjugate V D) := by
  change conjugate V M ≤ (conjugate V D).commutant
  rw [conjugate_commutant]
  exact conjugate_mono V h

theorem triple (V : Motion H) (h : Form.Triple D A B) :
    Form.Triple (conjugate V D) (conjugate V A) (conjugate V B) :=
  ⟨approximable V h.base,approximable V h.left,approximable V h.right,
    apart V h.px,apart V h.py,apart V h.xy⟩

theorem growth {m : ℕ} (hv : V Ω = Ω) (hi : conjugate V M ≤ R)
    (h : Growth M Ω D A B P m) :
    Growth R Ω (conjugate V D) (conjugate V A) (conjugate V B) P m := by
  intro s hs Y hy hn hx
  let X := V.conjStarAlgEquiv.symm Y
  have hm : X ∈ M.commutant := mem_conjugate.mp (by
    rw [← conjugate_commutant]
    exact anti hi hy)
  have hw : V (X Ω) = Y Ω := by
    change V (V.symm (Y (V Ω))) = _
    rw [hv,V.apply_symm_apply]
  have hr : ‖X‖ ≤ exp s := Relocate.bounded V.symm Y (Real.exp_pos _).le hn
  have hu : ‖X Ω‖ = 1 := by rw [← V.norm_map (X Ω),hw,hx]
  rw [← hw,← conjugate_join,chargeAt_conjugate V hu]
  exact h s hs X hm hr hu

theorem move_unit (hv : V Ω = Ω) (hx : ‖x‖ = 1) (D A B : VonNeumannAlgebra H) :
    Blend.fee (conjugate V D) (conjugate V A) (conjugate V B) Ω (V x) = Blend.fee D A B Ω x := by
  have hy := (V.norm_map x).trans hx
  simp only [Blend.fee,Form.conditional,Form.information,Read.Mix.direction_unit hx,
    Read.Mix.direction_unit hy,hx,hy,← conjugate_join,Stabilizer.reading V hx hv,
    chargeAt_conjugate V hx]

theorem move (hv : V Ω = Ω) (hΩ : ‖Ω‖ = 1) (D A B : VonNeumannAlgebra H) :
    center (Blend.fee (conjugate V D) (conjugate V A) (conjugate V B) Ω) Ω =
      center (Blend.fee D A B Ω) Ω ∘ V.symm := by
  have he (x : H) : Blend.fee (conjugate V D) (conjugate V A) (conjugate V B) Ω (V x) =
      Blend.fee D A B Ω x := by
    obtain ⟨hy,hx⟩ := Local.ray_spec hΩ x
    have hg : Local.UnitRay (V x) (V (Local.ray Ω x)) := by
      refine ⟨(V.norm_map _).trans hy,fun hn => ?_⟩
      have hh : x ≠ 0 := fun hh => hn (by rw [hh,map_zero])
      rw [← hx hh,Read.Mix.direction,Read.Mix.direction,V.norm_map,map_smul]
    rw [Blend.fee,hg.cut,V.norm_map,← Blend.fee,move_unit hv hy,Blend.fee,Blend.fee,
      (Local.ray_spec hΩ x).cut]
  have hz := he Ω
  rw [hv] at hz
  ext x
  rw [Function.comp_apply,center,center,V.symm.norm_map,hz,← he (V.symm x),V.apply_symm_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Price
end
