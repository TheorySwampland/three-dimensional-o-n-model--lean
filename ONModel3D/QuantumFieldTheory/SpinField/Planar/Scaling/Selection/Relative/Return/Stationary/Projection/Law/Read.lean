module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Green
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame

/-! Constant-test identities extend to arbitrary formal tests on the
common algebra because its maximal ideal is nilpotent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Restart.Layer (unitTest)
open Packet.Field Module MvPowerSeries IsLocalRing

theorem scalar_read_ext {ι R E : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℝ R] [AddCommGroup E] [Module ℝ E]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] R) {M : ℕ}
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)
    (L T : Series ι E →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ)
    (h : ∀ e, φ (L (embed e)) = φ (T (embed e))) (x : Series ι E) :
    φ (L x) = φ (T x) := by
  let J := (maximalIdeal (MvPowerSeries ι ℝ)).map φ.toRingHom
  let B := L - T
  have hB (e : E) : φ (B (embed e)) = 0 := by simp only [B,LinearMap.sub_apply,map_sub,h,sub_self]
  have hp (k : ℕ) (y : Series ι E) : φ (B y) ∈ J^k := by
    induction k generalizing y with
    | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
    | succ k ih =>
      obtain ⟨u,hu⟩ := remainder y
      have he := congrArg (fun z => φ (B z)) hu
      simp only [map_sub,hB,sub_zero,map_sum] at he
      rw [he,pow_succ']
      apply Ideal.sum_mem
      intro i hi
      rw [map_smul,smul_eq_mul,map_mul]
      have hx : X i ∈ maximalIdeal (MvPowerSeries ι ℝ) := by
        change ¬ IsUnit (X i : MvPowerSeries ι ℝ)
        rw [isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not,constantCoeff_X]
      exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem φ.toRingHom hx) (ih (u i))
  have hJ : J^(M+1) = ⊥ := by
    rw [← Ideal.map_pow]
    exact (Ideal.map_eq_bot_iff_le_ker φ.toRingHom).mpr hφ
  have hz := hp (M+1) x
  simpa only [hJ,Ideal.mem_bot,B,LinearMap.sub_apply,map_sub,sub_eq_zero] using hz

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

theorem packet_stationary_read (M : ℕ) (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (Center.reading s.dynamics.Q x) =
      a.eval M (Center.reading s.dynamics.Q (Return.Local.posterior s x)) := by
  let D := s.dynamics.Q
  let T := s.dynamics.T s.dynamics.potential
  let G := s.dynamics.F
  let H := change (step G) D
  have he (y : Series (Fin r) (regular v.fixed)) :
      a.eval M (Center.reading H y) = a.eval M (Center.reading D y) := by
    apply scalar_read_ext (a.eval M) (a.eval_tail M) (Center.reading H) (Center.reading D)
    intro f
    rw [Center.reading_embed,Center.reading_embed]
    exact atRoot_change a.experiment.zero s.dynamics.graph.zero a.centered a.conjugacy M _ D
  have hf : Center.reading D = (Center.reading H).comp (Return.Local.posterior s) := by
    apply scalar_ext
    intro f
    change Center.reading D (embed f) = Center.reading H (lift T (embed f))
    rw [← Center.adjoint T]
    exact congrArg (fun y => Center.reading y (embed f)) s.dynamics.law.fixed.symm
  conv_lhs => rw [hf]
  exact he (Return.Local.posterior s x)

theorem packetGreenConstant_read (M : ℕ) (f : regular v.fixed) :
    a.eval M (packetGreenConstant s f) = a.eval M (Center.reading s.dynamics.Q (embed f)) := by
  let D := Center.reading s.dynamics.Q
  have he := congrArg (fun x => a.eval M (D x)) (packetGreen_poisson s f)
  change a.eval M (D (packetGreen s f - Return.Local.posterior s (packetGreen s f))) =
    a.eval M (D (embed f - packetGreenConstant s f • embed (unitTest v.estimates))) at he
  rw [map_sub,map_sub,packet_stationary_read s a M (packetGreen s f),sub_self,
    map_sub,map_sub,map_smul,smul_eq_mul,map_mul] at he
  have h1 : a.eval M (D (embed (unitTest v.estimates))) = 1 :=
    (packet_posterior s a M).1
  rw [h1,mul_one] at he
  exact (sub_eq_zero.mp he.symm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
