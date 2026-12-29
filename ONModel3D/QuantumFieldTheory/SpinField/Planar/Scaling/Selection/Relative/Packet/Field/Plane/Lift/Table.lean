module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Initial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Average

/-! Finite contractions from the letter Hilbert space to the physical
ambient space. Passing to a larger box fixes each existing table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Lift

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {j n : ℕ}

def table (n : ℕ) : ((↥(box n) → A) → ℝ) →ₗ[ℝ] Radial.Ambient Q where
  toFun f := ((v.cylinder f).vector v.system).val
  map_add' f g := by
    have h : mean v.W n (f+g) = mean v.W n f + mean v.W n g := by
      funext ω
      simp only [mean,Pi.add_apply,add_mul,Finset.sum_add_distrib]
    apply Lp.ext
    refine ((v.cylinder _).represents v.system).trans ?_
    rw [h]
    exact ((v.cylinder f).represents v.system).symm.add
      ((v.cylinder g).represents v.system).symm |>.trans (Lp.coeFn_add _ _).symm
  map_smul' c f := by
    have h : mean v.W n (c • f) = c • mean v.W n f := by
      funext ω
      simp only [mean,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
    apply Lp.ext
    refine ((v.cylinder _).represents v.system).trans ?_
    rw [h,RingHom.id_apply]
    exact (((v.cylinder f).represents v.system).symm.const_smul c).trans (Lp.coeFn_smul _ _).symm

theorem table_bound (n : ℕ) (f : (↥(box n) → A) → ℝ) :
    ‖table v n f‖ ≤ ‖(Hilbert.tests v.q).expand (box n) f‖ := by
  have ht := mean_norm v.actual.draw (by decide : 0 < 2) n f
  simp only [Nat.cast_ofNat] at ht
  refine le_trans (le_of_eq ?_) (ht.trans_eq ?_)
  · change ‖((v.cylinder f).vector v.system).val‖ = _
    rw [← toReal_eLpNorm,Lp.norm_def,eLpNorm_congr_ae ((v.cylinder f).represents v.system)]
  rw [← toReal_eLpNorm,Lp.norm_def]

theorem table_refine (h : box j ⊆ box n) (f : (↥(box j) → A) → ℝ) :
    table v n (f ∘ project h) = table v j f := by
  apply Lp.ext
  refine ((v.cylinder _).represents v.system).trans ?_
  rw [← mean_refine v.W h (f := f) (g := f ∘ project h) (fun _ => rfl)]
  exact ((v.cylinder f).represents v.system).symm

def stage (n : ℕ) : Hilbert v.q →ₗ[ℝ] Radial.Ambient Q where
  toFun f := table v n (fun x => (source v.fixed).average (box n) x f)
  map_add' f g := by
    rw [← map_add]
    exact congrArg (table v n) (funext fun x => map_add _ f g)
  map_smul' c f := by
    rw [RingHom.id_apply,← map_smul]
    exact congrArg (table v n) (funext fun x => map_smul _ c f)

theorem stage_norm (n : ℕ) (F : Hilbert v.q) : ‖stage v n F‖ ≤ ‖F‖ := by
  have hl : ‖(source v.fixed).localize (box n) F‖ ≤ ‖F‖ :=
    (source v.fixed).localize_norm (box n) F
  rw [Sample.localize_apply,Sample.projection] at hl
  exact (table_bound v n (fun x => (source v.fixed).average (box n) x F)).trans hl

theorem stage_expand (h : box j ⊆ box n) (f : (↥(box j) → A) → ℝ) :
    stage v n ((Hilbert.tests v.q).expand (box j) f) = table v j f := by
  refine Eq.trans ?_ (table_refine v h f)
  exact congrArg (table v n) (funext ((source v.fixed).average_expand h f))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Lift
end
