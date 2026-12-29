module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Response.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Law.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Insertion.Variation.Mixed

/-! Extend the full-lattice covariance response from ordinary tests
to a formal test. The ordinary response is linear in the test as
well as in the inserted potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation
open Packet.Field Module MvPowerSeries IsLocalRing
open Stress.Fixed.Construction.Mesh.Root.Block (width)

theorem covariance_left {A ι : Type} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A] [DecidableEq ι]
    {q : Letters A} {m : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    (T : (ι →₀ ℕ) → End ℝ (regular hk)) (f g : regular hk) (d : ι →₀ ℕ) :
    covariance T f g d = covarianceLinear T g d f := by
  rw [covarianceLinear_apply,covariance,covariance,times_comm f g,convolve_comm]

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A} (s : Low.Setup v r)

def packetCovariance (f : regular v.fixed) :
    End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  summedResponse v.screen v.homogeneous
    (.inl rfl) (s.dynamics.posterior s.dynamics.potential s.dynamics.initial) f

theorem packetCovariance_hasSum (f : regular v.fixed) (z : Series (Fin r) (regular v.fixed))
    (d : Fin r →₀ ℕ) :
    HasSum (fun x => (term d
      (covarianceSeries (s.dynamics.T s.dynamics.potential) v.homogeneous f x z)).val)
      (term d (packetCovariance s f z)).val :=
  summedResponse_hasSum v.screen v.homogeneous (.inl rfl)
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial) f z d

def packetResponseCoefficient (z : Series (Fin r) ↥(v.U.Sym v.fixed)) (d : Fin r →₀ ℕ) :
    End ℝ (regular v.fixed) where
  toFun f := term d (packetCovariance s f (linear (v.U.I v.fixed) z))
  map_add' f g := by
    apply Subtype.ext
    let y := linear (v.U.I v.fixed) z
    refine (packetCovariance_hasSum s (f+g) y d).unique
      (((packetCovariance_hasSum s f y d).add (packetCovariance_hasSum s g y d)).congr_fun
        fun x => ?_)
    simp only [covarianceSeries_term,covariance_left,map_add,Finset.sum_add_distrib,Submodule.coe_add]
  map_smul' c f := by
    apply Subtype.ext
    let y := linear (v.U.I v.fixed) z
    have h := (c • ContinuousLinearMap.id ℝ (Hilbert v.q)).hasSum (packetCovariance_hasSum s f y d)
    refine (packetCovariance_hasSum s (c • f) y d).unique (h.congr_fun fun x => ?_)
    simp only [covarianceSeries_term,covariance_left,map_smul,smul_apply,ContinuousLinearMap.id_apply]
    rw [← Finset.smul_sum,Submodule.coe_smul_of_tower]

def packetResponse (z : Series (Fin r) ↥(v.U.Sym v.fixed)) :
    End (MvPowerSeries (Fin r) ℝ) (Series (Fin r) (regular v.fixed)) :=
  lift (packetResponseCoefficient s z)

theorem packetResponse_embed (z : Series (Fin r) ↥(v.U.Sym v.fixed)) (f : regular v.fixed) :
    packetResponse s z (embed f) = packetCovariance s f (linear (v.U.I v.fixed) z) := by
  apply Series.ext
  intro d
  rw [packetResponse,lift_embed]
  rfl

theorem reading_of_read_eq {ι R : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Algebra ℝ R] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : MvPowerSeries ι ℝ →ₐ[ℝ] R) {M : ℕ}
    (hφ : maximalIdeal (MvPowerSeries ι ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)
    (D : Series ι (Dual ℝ E)) {x y : Series ι E}
    (h : ∀ L : Dual ℝ E, φ (evaluate L x) = φ (evaluate L y)) :
    φ (Center.reading D x) = φ (Center.reading D y) := by
  have hz (L : Dual ℝ E) : φ (evaluate L (x-y)) = 0 := by
    rw [map_sub,map_sub,h,sub_self]
  have hd := lift_read_zero φ hφ (fun d => term d D) (x-y) hz LinearMap.id
  change φ (Center.reading D (x-y)) = 0 at hd
  rwa [map_sub,map_sub,sub_eq_zero] at hd

variable (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
  (Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)

theorem packetResponse_read (M : ℕ) (j : Fin r)
    (z : Series (Fin r) ↥(v.U.Sym v.fixed))
    (hz : ∀ L : Dual ℝ (regular v.fixed),
      a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) z) =
        a.eval M (evaluate (L.comp (packetGradient (v := v) 0)) (packetTangent s j)))
    (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (Center.reading s.dynamics.Q (packetResponse s z x)) =
      a.eval M (Center.reading s.dynamics.Q (partialTransfer j (Return.Local.posterior s) x)) := by
  apply scalar_read_ext (a.eval M) (a.eval_tail M)
    ((Center.reading s.dynamics.Q).comp (packetResponse s z))
    ((Center.reading s.dynamics.Q).comp (partialTransfer j (Return.Local.posterior s)))
  intro f
  simp only [LinearMap.comp_apply,packetResponse_embed,partialTransfer_embed]
  apply reading_of_read_eq (a.eval M) (a.eval_tail M) s.dynamics.Q
  intro L
  have hTf : Return.Local.posterior s (embed f) =
      ofFn (fun b => s.dynamics.T s.dynamics.potential b f) := by
    apply Series.ext
    intro d
    rw [Return.Local.posterior,lift_embed,term_ofFn]
  rw [hTf]
  exact packet_stationary_response s a M j z hz (.inl rfl)
    (s.dynamics.posterior s.dynamics.potential s.dynamics.initial) f L

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
