module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Euler
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Coordinate

/-! The Euler identity cancels its variable in the full formal ring.
Only afterward are the derivative columns read on the stationary algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Restart.Layer (gradient)
open Packet.Field Finset Module MvPowerSeries

variable {ι : Type} [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem euler_series_eq (j : ι) (w : Series ι E) :
    ofFn (rowEuler j (fun a => term a w)) = (X j : MvPowerSeries ι ℝ) • seriesPartial j w := by
  apply Series.ext
  intro d
  rw [term_ofFn,term_X]
  by_cases h : Finsupp.single j 1 ≤ d
  · have hj : 1 ≤ d j := Finsupp.single_le_iff.mp h
    let d' : ι →₀ ℕ := d - Finsupp.single j 1
    have hd : d' + Finsupp.single j 1 = d := tsub_add_cancel_of_le h
    have hj' : (d' j : ℝ) + 1 = d j := by
      rw [show d' j = d j - 1 by simp [d']]
      exact_mod_cast Nat.sub_add_cancel hj
    rw [ite_eq_left h,rowEuler,seriesPartial,term_ofFn]
    change (d j : ℝ) • term d w = ((d' j : ℝ)+1) • term (d' + Finsupp.single j 1) w
    rw [hd,hj']
  · have hj : d j = 0 := Nat.eq_zero_of_not_pos (fun hp => h (Finsupp.single_le_iff.mpr hp))
    rw [ite_eq_right h,rowEuler,hj,Nat.cast_zero,zero_smul]

private theorem evaluate_linear {F : Type*} [AddCommGroup F] [Module ℝ F]
    (L : F →ₗ[ℝ] ℝ) (P : E →ₗ[ℝ] F) (w : Series ι E) :
    evaluate L (linear P w) = evaluate (L.comp P) w := by
  ext d
  rw [evaluate_coeff,term_linear,evaluate_coeff,LinearMap.comp_apply]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    (s : Low.Setup v r)

theorem packetTangent_gradient_series (j : Fin r) (i : Site) :
    linear (packetGradient (v := v) i) (packetTransfer s (packetTangent s j)) =
      linear (gradient v.homogeneous v.estimates i) (seriesPartial j (outputPotential s)) := by
  apply Series.ext
  intro d
  rw [term_linear,term_linear]
  let b := Finsupp.single j 1
  have hb : b ≤ d+b := le_add_self
  have hO := congrArg (term (d+b)) (euler_series_eq j (outputPotential s))
  rw [term_ofFn,term_X,ite_eq_left hb,add_tsub_cancel_right] at hO
  have hW : term (d+b) (packetTransfer s (ofFn (rowEuler j (fun a => term a s.dynamics.W)))) =
      term d (packetTransfer s (packetTangent s j)) := by
    rw [euler_series_eq j s.dynamics.W,(packetTransfer s).map_smul,term_X,ite_eq_left hb,
      add_tsub_cancel_right,packetTangent]
  rw [← hW,← hO]
  exact packetEuler_gradient s j i (d+b)

theorem packetTangent_gradient (j : Fin r) (i : Site)
    (L : Dual ℝ (regular v.fixed)) :
    evaluate (L.comp (packetGradient (v := v) i)) (packetTransfer s (packetTangent s j)) =
      evaluate (L.comp (gradient v.homogeneous v.estimates i)) (seriesPartial j (outputPotential s)) := by
  rw [← evaluate_linear (ι := Fin r) (E := ↥(v.U.Sym v.fixed)) L (packetGradient (v := v) i)
      (packetTransfer s (packetTangent s j)),
    ← evaluate_linear (ι := Fin r) (E := ↥(regular v.fixed)) L (gradient v.homogeneous v.estimates i)
      (seriesPartial j (outputPotential s)),
    packetTangent_gradient_series s]

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

theorem packet_stationary_tangent (M : ℕ) (j : Fin r) (i : Site)
    (L : Dual ℝ (regular v.fixed)) :
    a.eval M (evaluate (L.comp (packetGradient (v := v) i)) (packetTransfer s (packetTangent s j))) =
      a.eval M (evaluate (L.comp (packetGradient (v := v) i))
        (packetTangent s j + ∑ k, pderiv j (s.dynamics.F k) • packetTangent s k)) := by
  let J := L.comp (packetGradient (v := v) i)
  let G := L.comp (gradient v.homogeneous v.estimates i)
  have hGL : evaluate G s.dynamics.potential = evaluate J s.dynamics.W := by
    change evaluate G (linear (E := ↥(v.U.Sym v.fixed)) (v.U.I v.fixed) s.dynamics.W) = _
    rw [evaluate_linear]
    rfl
  have hfd (k : Fin r) : pderiv k (evaluate J s.dynamics.W) = evaluate J (packetTangent s k) :=
    (evaluate_partial J s.dynamics.W k).symm
  rw [packetTangent_gradient s j i L]
  change a.eval M (evaluate G (seriesPartial j (change (step s.dynamics.F) s.dynamics.potential))) =
    a.eval M (evaluate J (packetTangent s j + ∑ k, pderiv j (s.dynamics.F k) • packetTangent s k))
  rw [evaluate_partial,evaluate_change (step_zero s.dynamics.graph.zero),hGL,
    real_subst_derivative (step_zero s.dynamics.graph.zero)]
  simp only [map_add,map_sum,map_mul,hfd,evaluate_smul,step]
  have hread (p : MvPowerSeries (Fin r) ℝ) :
      a.eval M (subst (step s.dynamics.F) p) = a.eval M p :=
    atRoot_step a.experiment.zero s.dynamics.graph.zero a.centered a.conjugacy M p
  simp only [hread]
  simp_rw [mul_add,Finset.sum_add_distrib]
  have hX : (∑ k, a.eval M (evaluate J (packetTangent s k)) * a.eval M (pderiv j (X k))) =
      a.eval M (evaluate J (packetTangent s j)) := by
    rw [Finset.sum_eq_single j,pderiv_X_self,map_one,mul_one]
    · intro k _ hkj
      rw [pderiv_X_of_ne hkj,map_zero,mul_zero]
    simp
  rw [hX]
  congr 1
  exact sum_congr rfl fun k _ => mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
