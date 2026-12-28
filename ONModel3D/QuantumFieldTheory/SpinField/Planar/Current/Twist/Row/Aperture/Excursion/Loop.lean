module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Hitting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Linear.Row

/-! A loop that reaches an intact distant cube pays the charge
amplitude. Only that cube needs to be intact before the loop starts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Scaling.Thermal.Length.Arrival
open Chosen (graph Law)
open scoped ENNReal Classical

variable {N i j t r m : ℕ} {o z : Site} {q : ↥(box N) → ℝ} {a b x y : ↥(box N)}

open Scaling.Thermal.Length
open Scaling.Record.Contact (WeakHit disk around around_mem around_card cube_upper clock clock_pos)
open Qualification (amplitude amplitude_pos amplitude_antitone)
open Critical (mem_box_norm)

variable {ν : Law} {B : ℕ} {K C : ℝ}

theorem loop (hν : IsFreeBoundaryState betaChi ν) (hB : 10 ≤ B) (hK : 0 < K)
    (hs : Scale ν i j C) (hij : i ≤ j) (ht : WeakHit ν B K N i z)
    (hq : Linear.Clear q z (B * 2^i))
    (hx : (B:ℝ) * 2^i + 2^i < dist x.val z) :
    visit (graph N) q x x (cube z (2^i)) ≤
      ENNReal.ofReal (K * 21^3 * C * amplitude ν (2^j)) := by
  have hr : around z (B * 2^i) ⊆ box N := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    exact hq.room _ hu
  have hy : around z (10 * 2^i) ⊆ box N := by
    intro v hv
    apply hr
    exact around_mem.mpr ((around_mem.mp hv).trans
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hB)))
  let D := disk N z (B * (2:ℝ)^i)
  have hb : (10:ℝ) ≤ B := by exact_mod_cast hB
  have h₁ (u : ↥(box N)) (hu : u.val-z ∈ box (2^i)) : D u := by
    have h := mem_box_norm.mp hu
    rw [Nat.cast_pow,Nat.cast_two] at h
    change dist u.val z ≤ _
    rw [dist_eq_norm]
    exact h.trans (le_mul_of_one_le_left (by positivity) (by linarith only [hb]))
  have h₂ (u : ↥(around z (10*2^i))) : D (Scaling.Record.Contact.embed hy u) := by
    have h := around_mem.mp u.property
    push_cast at h
    change dist u.val z ≤ _
    rw [dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right hb (by positivity))
  have he (u : ↥(box N)) (hu : D u) : q u = 1 := by
    apply hq.intact
    rw [cube,mem_box_norm,← dist_eq_norm]
    push_cast
    exact hu
  have hx' : ¬ D x := not_le.mpr (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hx)
  have hsat := hitting (graph N) (ht hr hy) h₁ h₂ hq.nonneg hq.upper he hx' hx'
  have ha (u : ↥(around z (10*2^i))) : (2:ℝ)^i <
      dist x.val (Scaling.Record.Contact.embed hy u).val := by
    have hu : dist (Scaling.Record.Contact.embed hy u).val z ≤ (B:ℝ) * 2^i := h₂ u
    linarith only [hx,hu,dist_triangle x.val (Scaling.Record.Contact.embed hy u).val z]
  have hg := clock_pos hν i
  have had := amplitude_pos hν (2^j)
  have hC := hs.pos
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hg).ne' ENNReal.ofReal_ne_top).mp
  refine hsat.trans ?_
  refine (mul_le_mul_right (Finset.sum_le_card_nsmul Finset.univ _ _
    (fun u _ => ENNReal.ofReal_le_ofReal (hs.charge hq.upper (ha u)))) _).trans ?_
  rw [Finset.card_univ,Fintype.card_coe,around_card,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),← ENNReal.ofReal_mul hK.le,← ENNReal.ofReal_mul hg.le]
  have hc : ((box (10*2^i)).card : ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    have h := cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at h ⊢
    exact h
  have hw := amplitude_antitone hν (Nat.pow_le_pow_right (by decide : 0 < 2) hij)
  refine ENNReal.ofReal_le_ofReal ?_
  rw [clock]
  calc
    _ ≤ K * (21^3 * ((2:ℝ)^i)^3 * (C * amplitude ν (2^j)^2)) := by gcongr
    _ = ((2:ℝ)^i)^3 * amplitude ν (2^j) * (K * 21^3 * C * amplitude ν (2^j)) := by ring
    _ ≤ _ := by gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion
end
