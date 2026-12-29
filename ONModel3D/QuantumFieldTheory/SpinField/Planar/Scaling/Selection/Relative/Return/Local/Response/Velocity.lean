module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Arc
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Near

/-! Remove the common factor of the parameter from the derivative along an arc.
The velocity then lives one order lower than the arc, as does the total
insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Arc (RealJet Jet.t)
open Measured (euler euler_apply top)
open Selection.Valuation (reduction reduction_apply)
open Letter.Period (seriesPartial)
open NonGaussian (betaChi)
open Letter.Packet.Field.Low (Outer)
open Pair (raw)
open Smooth (Available)

variable {n : ℕ}

private theorem reduction_polynomial (p : Polynomial ℂ) :
    reduction n (p : PowerSeries ℂ) = Jet.mk n p := by
  rw [reduction_apply,Jet.mk_eq_iff,Polynomial.X_pow_dvd_iff]
  intro j hj
  rw [Polynomial.coeff_sub,PowerSeries.coeff_trunc,ite_eq_left hj,Polynomial.coeff_coe,sub_self]

theorem euler_dot (x z : Jet ℂ (n+1)) (h : Jet.project n z = Jet.dot n x) :
    euler (n+1) x = Jet.t ℂ (n+1) * z := by
  obtain ⟨p,rfl⟩ := Jet.mk_surjective (n+1) x
  have he : euler (n+1) (Jet.mk (n+1) p) = Jet.t ℂ (n+1) * Jet.mk (n+1) (Polynomial.derivative p) := by
    rw [← reduction_polynomial,euler_apply,Selection.Linear.E_apply,PowerSeries.derivative_coe,
      ← Polynomial.coe_X,← Polynomial.coe_mul,reduction_polynomial,map_mul]
    rfl
  rw [he,← sub_eq_zero,← mul_sub]
  refine Jet.project_killed (Jet.constant_t ℂ (n+1)) ?_
  rw [map_sub,h,Jet.dot_mk,Jet.project,Jet.truncate_mk,sub_self]

theorem project_parameter {x : Jet ℂ (n+1)} (h : Jet.t ℂ (n+1) * x = 0) : Jet.project n x = 0 := by
  refine top (n := n+1) ?_ n (Nat.lt_succ_self n)
  rw [← Polynomial.coe_X,reduction_polynomial]
  exact h

private theorem lift_functional (ℓ : Dual ℝ (Jet ℂ n)) :
    ∃ ℓ' : Dual ℝ (Jet ℂ (n+1)), ∀ x, ℓ' (Jet.t ℂ (n+1) * x) = ℓ (Jet.project n x) := by
  let f : Jet ℂ (n+1) →ₗ[ℝ] Jet ℂ (n+1) := LinearMap.mulLeft ℝ (Jet.t ℂ (n+1))
  let g : Dual ℝ (Jet ℂ (n+1)) := ℓ.comp ((Jet.project n).restrictScalars ℝ).toLinearMap
  have hg : g ∈ LinearMap.range f.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    intro x hx
    change ℓ (Jet.project n x) = 0
    rw [project_parameter hx,map_zero]
  obtain ⟨ℓ',h⟩ := hg
  exact ⟨ℓ',fun x => DFunLike.congr_fun h x⟩

variable (w : Letter.Period.Neutral s)

/-- The arc without its highest coefficient. -/
def lower (ψ : B →ₐ[ℝ] RealJet (n+1)) : B →ₐ[ℝ] RealJet n := (RealJet.project n).comp ψ

/-- The velocity of an arc and the response of the stationary law along it. -/
structure Moves (ψ : B →ₐ[ℝ] RealJet (n+1)) (u : Fin r → Jet ℂ n) : Prop where
  chain : ∀ c : R, RealJet.dot n (ψ (a.eval M c)) =
    ∑ i, u i * (lower a M ψ (a.eval M (pderiv i c))).val
  balanced : ∀ ℓ : Dual ℝ (Jet ℂ n), Balanced a M w fun i => weigh a M (lower a M ψ) ℓ (u i)
  law : ∀ (ℓ : Dual ℝ (Jet ℂ n)) (x : Test), HasSum
    (fun y => ∑ i, weigh a M (lower a M ψ) ℓ (u i) (a.eval M (raw s y x (w.centered i))))
    (ℓ (RealJet.dot n (ψ (a.eval M (reading s.dynamics.Q x)))) - ∑ i,
      weigh a M (lower a M ψ) ℓ (u i) (a.eval M (reading s.dynamics.Q (seriesPartial i x))))

theorem exists_moves {ν : Collision.State} {S₀ : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S₀ p) (he : Outer v) (h : Available s) (hn : n+1 ≤ M)
    (ψ : B →ₐ[ℝ] RealJet (n+1)) : ∃ u : Fin r → Jet ℂ n, Moves a M w ψ u := by
  choose z hz using fun i => Jet.project_surjective (F := ℂ) n
    (Jet.dot n (Letter.Period.position ψ i))
  let N := (Letter.Period.Separated.along hn ψ).mapMatrix (a.marker M)
  let U : Fin r → Jet ℂ (n+1) := N.mulVec z
  have hU (i : Fin r) : a.arcVelocity hn ψ i = Jet.t ℂ (n+1) * U i := by
    have hs : Letter.Period.Separated.speed ψ = Jet.t ℂ (n+1) • z :=
      funext fun j => euler_dot _ _ (hz j)
    change N.mulVec (Letter.Period.Separated.speed ψ) i = _
    rw [hs,Matrix.mulVec_smul]
    rfl
  let u (i : Fin r) := Jet.project n (U i)
  have hdot (x : RealJet (n+1)) : ∃ y : Jet ℂ (n+1),
      Jet.project n y = RealJet.dot n x ∧ euler (n+1) x.val = Jet.t ℂ (n+1) * y := by
    obtain ⟨y,hy⟩ := Jet.project_surjective (F := ℂ) n (RealJet.dot n x)
    exact ⟨y,hy,euler_dot _ _ hy⟩
  have hweigh {ℓ : Dual ℝ (Jet ℂ n)} {ℓ' : Dual ℝ (Jet ℂ (n+1))}
      (hl : ∀ x, ℓ' (Jet.t ℂ (n+1) * x) = ℓ (Jet.project n x)) (i : Fin r) (x : B) :
      weigh a M ψ ℓ' (a.arcVelocity hn ψ i) x = weigh a M (lower a M ψ) ℓ (u i) x := by
    change ℓ' (a.arcVelocity hn ψ i * (ψ x).val) = ℓ (u i * Jet.project n (ψ x).val)
    rw [hU,mul_assoc,hl,map_mul]
  refine ⟨u,?_,?_,?_⟩
  · intro c
    obtain ⟨y,hy,hy'⟩ := hdot (ψ (a.eval M c))
    have ha := a.arc_euler hn ψ c
    change euler (n+1) (ψ (a.eval M c)).val = _ at ha
    rw [hy'] at ha
    have hz' : Jet.t ℂ (n+1) * (y - ∑ i, U i * a.arcRead ψ (pderiv i c)) = 0 := by
      rw [mul_sub,ha,mul_sum,sub_eq_zero]
      exact sum_congr rfl fun i _ => by rw [hU,mul_assoc]
    have hq := project_parameter hz'
    rw [map_sub,sub_eq_zero,hy,map_sum] at hq
    rw [hq]
    exact sum_congr rfl fun i _ => map_mul _ _ _
  · intro ℓ k x
    obtain ⟨ℓ',hl⟩ := lift_functional ℓ
    simp only [← hweigh hl]
    change ∑ i, ℓ' (a.arcVelocity hn ψ i * (ψ (a.eval M (blockEntry w k i) * x)).val) =
      ℓ' (a.arcVelocity hn ψ k * (ψ x).val)
    rw [← map_sum,← velocity_fixed a M w hn ψ hν hS hp hQ he k,sum_mul]
    refine congrArg ℓ' (sum_congr rfl fun i _ => ?_)
    rw [map_mul,Subalgebra.coe_mul,Letter.Period.StationaryCoordinates.arcRead_apply]
    ring
  · intro ℓ x
    obtain ⟨ℓ',hl⟩ := lift_functional ℓ
    have hr := arc_response a M w hn ψ hν hS hp hQ he h ℓ' x
    simp only [← hweigh hl]
    obtain ⟨y,hy,hy'⟩ := hdot (ψ (a.eval M (reading s.dynamics.Q x)))
    rw [← hy,← hl,← hy']
    simp only [map_sub,map_sum] at hr
    exact hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
