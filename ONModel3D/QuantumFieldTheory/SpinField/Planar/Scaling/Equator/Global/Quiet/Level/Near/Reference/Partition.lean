module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Reference.Twist
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Polar.Relative
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

/-! Use the difference of the actual two bounded operators. Its
action on the projected subspace alone would not determine its
expectation in a vector prepared from the commutant. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Critical Filter MeasureTheory
open Planar.Recovery.Plane (space)
open Polar (Acts)

open scoped InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {X Y : Field 2 → ℝ} {c d : ℝ} {B C : H →L[ℂ] H}

theorem difference (r : ℝ) (h : TraceAction M j c X) (g : TraceAction M j d Y) :
    TraceAction M j (|r| *(c+d)) (fun w => r*(X w-Y w)) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,sub_eq_add_neg] using
    (h.add (g.smul (-1))).smul r

theorem difference_reading (r : ℝ) (h : TraceAction M j c X) (g : TraceAction M j d Y) :
    Dyson.reading (difference r h g) = r • (Dyson.reading h - Dyson.reading g) := by
  apply Lp.ext
  filter_upwards [Dyson.reading_ae (difference r h g),Dyson.reading_ae h,Dyson.reading_ae g,
    Lp.coeFn_smul r (Dyson.reading h - Dyson.reading g),Lp.coeFn_sub (Dyson.reading h) (Dyson.reading g)] with w hw hx hy hs hd
  rw [hw,hs,Pi.smul_apply,hd,Pi.sub_apply,hx,hy,smul_eq_mul]

theorem difference_acts (r : ℝ) (h : TraceAction M j c X) (g : TraceAction M j d Y)
    (hB : Acts j X B) (hC : Acts j Y C) :
    Acts j (fun w => r*(X w-Y w)) ((r:ℂ) • (B-C)) := by
  intro U Z hZ
  obtain ⟨_,_,_,_,hu⟩ := h.lower
  obtain ⟨_,_,_,_,hv⟩ := g.lower
  obtain ⟨P,hp,_⟩ := hu U
  obtain ⟨R,hr,_⟩ := hv U
  have he : Z = (r:ℂ) • (P-R) := by
    apply Lp.ext
    filter_upwards [hZ,hp,hr,Lp.coeFn_smul (r:ℂ) (P-R),Lp.coeFn_sub P R] with w hw h₁ h₂ h₃ h₄
    rw [hw,h₃,Pi.smul_apply,h₄,Pi.sub_apply,h₁,h₂,Complex.ofReal_mul,Complex.ofReal_sub,
      smul_eq_mul]
    ring
  rw [_root_.smul_apply,sub_apply,hB U P hp,hC U R hr,he,map_smul,map_sub,map_smul,map_sub]

omit [CompleteSpace H] in
theorem difference_read (r : ℝ) (B C : H →L[ℂ] H) (x : H) :
    read ((r:ℂ) • (B-C)) x = r * (read B x - read C x) := by
  unfold read Perturb.charge
  rw [_root_.smul_apply,sub_apply,inner_smul_right,inner_sub_right,Complex.re_ofReal_mul,
    Complex.sub_re]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

/-! The partition of any fixed multiple of a difference of two
late trace cutoffs tends to one. The same tame bound works along
every diagonal sequence of pairs. -/

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference

open Critical Filter MeasureTheory Real
open Planar.Recovery.Plane (space vacuum project vacuum_ae norm_vacuum)
open Polar (tame_neg tame_scale tame_closed tame_sweep sweep_continuous expVector_tendsto)
open Dyson (reading sweep)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {c : ℕ → ℝ} {X : ℕ → Field 2 → ℝ} {σ : ℝ} {x : Lp ℝ 2 Q.toMeasure}

theorem diff_tame {y : Lp ℝ 2 Q.toMeasure} (r : ℝ)
    (hx : Tame Q.toMeasure rate σ x) (hy : Tame Q.toMeasure rate σ y) :
    Tame Q.toMeasure rate ((|r|+1)*(2*σ)) (r • (x-y) : Lp ℝ 2 Q.toMeasure) := by
  apply tame_scale
  rw [sub_eq_add_neg]
  exact (Tame.add rate_pos hx (tame_neg hy)).congr (Lp.coeFn_add x (-y)).symm

theorem zero_vector {x : Lp ℝ 2 Q.toMeasure} (hx : x = 0)
    (he : MemLp (fun w => exp (x w)) 2 Q.toMeasure) : expVector he = Planar.Recovery.Plane.vacuum Q := by
  have hh : lift he = (Planar.Recovery.Plane.vacuum Q).val := by
    apply Lp.ext
    subst x
    filter_upwards [lift_ae he,vacuum_ae Q,Lp.coeFn_zero ℝ 2 Q.toMeasure] with w hw hv hz
    rw [hw,hv,hz,Pi.zero_apply,exp_zero,Complex.ofReal_one]
  rw [expVector,hh]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

variable (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hX : ∀ n, TraceAction M j (c n) (X n)) (hσ : 0 < σ)
    (hb : ∀ n, Tame Q.toMeasure rate σ (Dyson.reading (hX n)))
    (hx : Tendsto (fun n => Dyson.reading (hX n)) atTop (𝓝 x))

include hσ hb in
theorem diff_mem (r : ℝ) (n m : ℕ) :
    MemLp (fun w => exp (sweep ht (Dyson.reading (difference r (hX n) (hX m))) w)) 2 Q.toMeasure := by
  rw [difference_reading r (hX n) (hX m)]
  exact (tame_sweep ht (diff_tame r (hb n) (hb m))).exp_mem rate_pos (by positivity)

include hx in
theorem small_partition (r : ℝ) :
    ∀ᶠ m in atTop, ∀ᶠ n in atTop, 2*log ‖j (expVector (diff_mem ht hX hσ hb r n m))‖ ≤ 1 := by
  by_contra h
  rw [not_eventually] at h
  choose u hu hu' using fun k : ℕ => (h.and_eventually (eventually_ge_atTop k)).exists
  have hv (k) := not_eventually.mp (hu k)
  choose v hv' hv'' using fun k : ℕ => ((hv k).and_eventually (eventually_ge_atTop k)).exists
  have ht₁ := tendsto_atTop_mono hu' tendsto_id
  have ht₂ := tendsto_atTop_mono hv'' tendsto_id
  let Y := fun k => sweep ht (Dyson.reading (difference r (hX (v k)) (hX (u k))))
  let τ := π*((|r|+1)*(2*σ))
  have hτ : 0 < τ := by unfold τ; positivity
  have hy (k) : Tame Q.toMeasure rate τ (Y k) := by
    unfold Y
    rw [difference_reading r (hX (v k)) (hX (u k))]
    exact tame_sweep ht (diff_tame r (hb _) (hb _))
  have he : sweep ht (r • (x-x)) = 0 := by
    rw [sub_self,smul_zero]
    simpa only [zero_smul] using Polar.sweep_smul ht 0 x
  have hY : Tendsto Y atTop (𝓝 0) := by
    rw [← he]
    refine (((sweep_continuous ht).tendsto _).comp
      (((hx.comp ht₂).sub (hx.comp ht₁)).const_smul r)).congr fun k => ?_
    simp only [Y,Function.comp_apply]
    rw [difference_reading r (hX (v k)) (hX (u k))]
  have hy₀ := (tame_closed Q τ).mem_of_tendsto hY (.of_forall hy)
  have ha := (expVector_tendsto hτ hy hy₀ hY j).norm
  rw [zero_vector rfl,j.norm_map,norm_vacuum] at ha
  have hc := (ha.log one_ne_zero).const_mul 2
  rw [log_one,mul_zero] at hc
  obtain ⟨k,hk⟩ := (hc.eventually_lt_const zero_lt_one).exists
  exact hv' k hk.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Reference
end
