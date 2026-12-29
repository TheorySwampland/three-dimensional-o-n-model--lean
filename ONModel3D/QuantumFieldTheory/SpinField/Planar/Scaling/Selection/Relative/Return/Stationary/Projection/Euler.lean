module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.RootCross
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Bayes

/-! The common, actual one-letter equation identifies the Euler
derivative of the forward potential with the unaveraged block transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation
open Meet.Restart.Layer (block touch touchMap gradient eliminate_gradient)
open Packet.Field Center Finset Module

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r)

private theorem letter_gradient_agrees (i : Site) (x y : ↥({i} : Finset Site) → A)
    (R : regular v.fixed) :
    (atLetter v.estimates i x - atLetter v.estimates i y) (touch v.fixed v.homogeneous i R) =
      (atLetter v.estimates i x - atLetter v.estimates i y) (gradient v.homogeneous v.estimates i R) := by
  let U := touch v.fixed v.homogeneous i R
  have hu := eliminate_idem v.estimates i U
  change _ = (atLetter v.estimates i x - atLetter v.estimates i y) (U - eliminate v.estimates i U)
  simp only [LinearMap.sub_apply,map_sub,atLetter_fixed _ _ _ hu,sub_self,sub_zero]
  rfl

private theorem centered_separates (i : Site) (R : regular v.fixed)
    (hR : eliminate v.estimates i R = 0)
    (he : ∀ x y : ↥({i} : Finset Site) → A,
      (atLetter v.estimates i x - atLetter v.estimates i y) R = 0) :
    R = 0 := by
  let y : ↥({i} : Finset Site) → A := fun _ => Classical.choice inferInstance
  have hs (x : ↥({i} : Finset Site) → A) :
      flag {i} x R = flag {i} x (atLetter v.estimates i y R) := by
    have hxy : atLetter v.estimates i x R = atLetter v.estimates i y R := sub_eq_zero.mp (he x y)
    rw [← flag_atLetter v.estimates i x R,hxy]
  have hr : R = atLetter v.estimates i y R := by
    calc
      _ = ∑ x, (label (hk := v.fixed)).mark {i} x R := ((label (hk := v.fixed)).total {i} R).symm
      _ = ∑ x, (label (hk := v.fixed)).mark {i} x (atLetter v.estimates i y R) :=
        sum_congr rfl fun x _ => hs x
      _ = _ := (label (hk := v.fixed)).total {i} _
  have h := congrArg (eliminate v.estimates i) hr
  rw [atLetter_outside,hR] at h
  exact hr.trans h.symm

theorem packetEuler_gradient (j : Fin r) (i : Site) (d : Fin r →₀ ℕ) :
    let W := ofFn (rowEuler j (fun a => term a s.dynamics.W))
    packetGradient (v := v) i (term d (packetTransfer s W)) =
      gradient v.homogeneous v.estimates i
        (rowEuler j (fun a => term a (outputPotential s)) d) := by
  intro W
  let h := s.dynamics.potential
  let T := s.dynamics.T h
  let H := fun d => touch v.fixed v.homogeneous i (term d (outputPotential s))
  have hH : H 0 = 0 := by simp only [H,output_origin,Meet.Restart.Layer.touch_zero]
  have hT := s.dynamics.posterior h s.dynamics.initial
  obtain ⟨V,hV,hRoot⟩ := packet_missing_root s i
  let p (x : ↥({i} : Finset Site) → A) := missingLetter v.estimates i x V
  have hp (x : ↥({i} : Finset Site) → A) :
      (fun d => numeratorLetter v.estimates i x ((boltzmann v.estimates H hH).entry d)) =
        convolve (p x) (fun d => eliminate v.estimates i ((boltzmann v.estimates H hH).entry d)) := by
    apply numerator_of_read _ x (p x) (fun a => hV.outside (likelihood v.estimates i x) a)
    refine (hRoot x).trans ?_
    apply Series.ext
    intro a
    rw [lift_embed,term_ofFn]
    rfl
  let J : Row (Fin r) v.fixed := fun k =>
    gradient v.homogeneous v.estimates i (rowEuler j (fun a => term a (outputPotential s)) k)
  let L : Row (Fin r) v.fixed := fun k => gradient v.homogeneous v.estimates i
    (∑ a ∈ antidiagonal k, T a.2 (block v.fixed v.homogeneous (rowEuler j (fun b => term b h) a.1)))
  have hpair (x y : ↥({i} : Finset Site) → A) :
      (atLetter v.estimates i x - atLetter v.estimates i y) (L d) =
        (atLetter v.estimates i x - atLetter v.estimates i y) (J d) := by
    have hz (t : ℝ) : term 0 (seriesDilation j t h) = 0 := by
      simp [seriesDilation,h,s.dynamics.initial]
    have hc := cross_velocity (h := fun t => seriesDilation j t h) (i := i)
      (T := fun t k => t^(k j) • T k) (U := fun t k => t^(k j) • V k)
      v.homogeneous v.screen hz (dilated_radial j h)
      (fun t => predicts_dilation j t s.dynamics.initial hT)
      (fun t => predicts_dilation j t s.dynamics.initial hV) x y 1
    simp only [missingLetter,LinearMap.smul_apply,dilation_velocity,one_pow,one_smul,
      seriesDilation,term_ofFn] at hc
    change convolve (p y) (rowEuler j (p x)) - convolve (p x) (rowEuler j (p y)) =
      convolve (convolve (p x) (p y))
        (fun k => (atLetter v.estimates i x - atLetter v.estimates i y) (L k)) at hc
    have hR := euler_letter_cross j hH i p hp x y
    have hscore (k : Fin r →₀ ℕ) :
        (atLetter v.estimates i x - atLetter v.estimates i y) (rowEuler j H k) =
          (atLetter v.estimates i x - atLetter v.estimates i y) (J k) := by
      have he : rowEuler j H k = touch v.fixed v.homogeneous i
          (rowEuler j (fun a => term a (outputPotential s)) k) :=
        (map_smul (touchMap v.fixed v.homogeneous i) _ _).symm
      rw [he,letter_gradient_agrees]
    simp_rw [hscore] at hR
    have hzero := sub_eq_zero.mpr (hc.symm.trans hR)
    rw [← convolve_sub,convolve_assoc v.estimates] at hzero
    have hY := cancel_convolve (e := v.estimates) (letter_base_inverse hV x) hzero
    have hX := cancel_convolve (e := v.estimates) (letter_base_inverse hV y) hY
    exact sub_eq_zero.mp (congrFun hX d)
  have hLJ : L d = J d := by
    apply sub_eq_zero.mp (centered_separates (v := v) i (L d - J d) ?_ ?_)
    · unfold L J
      rw [map_sub,eliminate_gradient,eliminate_gradient,sub_zero]
    intro x y
    rw [map_sub,hpair x y,sub_self]
  change _ = J d
  rw [packetTransfer_gradient s,← hLJ]
  unfold L
  rw [map_sum,← Finsupp.sum_antidiagonal_swap d
    (fun a b => gradient v.homogeneous v.estimates i
      (T a (block v.fixed v.homogeneous (rowEuler j (fun k => term k h) b))))]
  refine sum_congr rfl fun a _ => ?_
  congr 1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
