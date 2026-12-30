module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Symmetry.Range
public import UniqueCFT.Analysis.Rigidity.Ward.Difference

/-! In every band away from energy three the transport has a single real growth
rate different from one, up to nilpotent matrices of jets. -/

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

open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Ward (Order difference difference_apply)
open Smooth (insertionScale)

section Algebra

variable {n : ℕ} {I K : Type*} [Fintype I] [Fintype K] [DecidableEq I] [DecidableEq K]

theorem order_orbit {X E : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup E] [Module ℝ E]
    {A : Module.End ℝ X} {q : ℝ} {k : ℕ} (h : (A-q • 1)^k = 0) (θ : X →ₗ[ℝ] E) (x : X) :
    Order q k (fun d => θ ((A^d) x)) := by
  have hd (x : X) : difference q (fun d => θ ((A^d) x)) = fun d => θ ((A^d) ((A-q • 1) x)) := by
    funext d
    rw [difference_apply,LinearMap.sub_apply,map_sub,map_sub,← mul_apply_eq_comp,← pow_succ,
      LinearMap.smul_apply,one_apply_eq_self,map_smul,map_smul]
  have hp (k : ℕ) (x : X) : ((difference q)^k) (fun d => θ ((A^d) x)) =
      fun d => θ ((A^d) (((A-q • 1)^k) x)) := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ,mul_apply_eq_comp,hd,ih]
      funext d
      have h : ((A-q • 1)^(k+1)) x = ((A-q • 1)^k) ((A-q • 1) x) := by rw [pow_succ (A-q • 1) k]; rfl
      rw [h]
  rw [Order,hp,h]
  funext d
  rw [LinearMap.zero_apply,map_zero,map_zero]
  rfl

theorem matrix_nilpotent {A : Matrix I I (Jet ℂ n)} (hA : ∀ i j, Jet.constant ℂ n (A i j) = 0) :
    A^(n+1) = 0 := by
  have hp (k : ℕ) (i j : I) : (Jet.t ℂ n)^k ∣ (A^k) i j := by
    induction k generalizing i j with
    | zero => rw [pow_zero]; exact one_dvd _
    | succ k ih =>
      have ht : (Jet.t ℂ n)^(k+1) = (Jet.t ℂ n)^k*Jet.t ℂ n := pow_succ _ _
      have hs : (A^(k+1)) i j = ∑ l, (A^k) i l*A l j := by rw [pow_succ,Matrix.mul_apply]
      rw [hs,ht]
      exact Finset.dvd_sum fun l _ => mul_dvd_mul (ih i l) (Jet.constant_dvd.mp (hA l j))
  ext i j
  have h := hp (n+1) i j
  rw [Jet.t_nil,zero_dvd_iff] at h
  exact h

theorem transport_order {A : Matrix I I (Jet ℂ n)} {D : Matrix K K (Jet ℂ n)} {α δ : ℝ}
    (hA : ∀ i j, Jet.constant ℂ n (A i j) = 0) (hD : ∀ i j, Jet.constant ℂ n (D i j) = 0)
    {E : Type*} [AddCommGroup E] [Module ℝ E] (θ : Matrix I K (Jet ℂ n) →ₗ[ℝ] E)
    (X : Matrix I K (Jet ℂ n)) :
    ∃ k, Order (α*δ) k (fun d => θ ((α • (1+A))^d * X * (δ • (1+D))^d)) := by
  let l : Module.End ℝ (Matrix I K (Jet ℂ n)) :=
    { toFun := fun X => A*X, map_add' := Matrix.mul_add A, map_smul' := fun c X => Matrix.mul_smul A c X }
  let r : Module.End ℝ (Matrix I K (Jet ℂ n)) :=
    { toFun := fun X => X*D, map_add' := fun X Y => Matrix.add_mul X Y D
      map_smul' := fun c X => Matrix.smul_mul c X D }
  have hl (k : ℕ) (X) : (l^k) X = A^k*X := by
    induction k generalizing X with
    | zero => rw [pow_zero,pow_zero,Matrix.one_mul]; rfl
    | succ k ih => rw [pow_succ l k,mul_apply_eq_comp,ih,pow_succ A k,Matrix.mul_assoc]; rfl
  have hr (k : ℕ) (X) : (r^k) X = X*D^k := by
    induction k generalizing X with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one]; rfl
    | succ k ih => rw [pow_succ r k,mul_apply_eq_comp,ih,pow_succ' D k,← Matrix.mul_assoc]; rfl
  have hl₀ : IsNilpotent l := ⟨n+1,LinearMap.ext fun X => by
    rw [hl,matrix_nilpotent hA,Matrix.zero_mul]; rfl⟩
  have hr₀ : IsNilpotent r := ⟨n+1,LinearMap.ext fun X => by
    rw [hr,matrix_nilpotent hD,Matrix.mul_zero]; rfl⟩
  have hc : Commute l r := LinearMap.ext fun X => (Matrix.mul_assoc A X D).symm
  let N := l+r+l*r
  have hN : IsNilpotent N := by
    have h₁ : IsNilpotent (l+r) := hc.isNilpotent_add hl₀ hr₀
    have h₂ : IsNilpotent (l*r) := hc.isNilpotent_mul_left hr₀
    have h₃ : Commute (l+r) (l*r) :=
      ((Commute.refl l).mul_right hc).add_left (hc.symm.mul_right (Commute.refl r))
    exact h₃.isNilpotent_add h₁ h₂
  obtain ⟨k,hk⟩ := hN
  let F : Module.End ℝ (Matrix I K (Jet ℂ n)) := (α*δ) • (1+N)
  have hF (d : ℕ) : (F^d) X = (α • (1+A))^d*X*(δ • (1+D))^d := by
    induction d with
    | zero => simp only [pow_zero,Matrix.one_mul,Matrix.mul_one,one_apply_eq_self]
    | succ d ih =>
      have hs : (α • (1+A))^(d+1)*X*(δ • (1+D))^(d+1) =
          (α • (1+A))*((α • (1+A))^d*X*(δ • (1+D))^d)*(δ • (1+D)) := by
        rw [pow_succ' (α • (1+A)) d,pow_succ (δ • (1+D)) d]
        simp only [Matrix.mul_assoc]
      rw [pow_succ' F d,mul_apply_eq_comp,ih,hs]
      generalize (α • (1+A))^d*X*(δ • (1+D))^d = Y
      change (α*δ) • (Y+(A*Y+Y*D+A*(Y*D))) = _
      simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,Matrix.one_mul,
        Matrix.mul_one,Matrix.mul_assoc,smul_add,smul_smul,mul_comm δ α]
      abel
  refine ⟨k,?_⟩
  have hz : (F-(α*δ) • 1)^k = 0 := by
    have : F-(α*δ) • 1 = (α*δ) • N := by dsimp only [F]; rw [smul_add,add_sub_cancel_left]
    rw [this,smul_pow,hk,smul_zero]
  have h := order_orbit hz θ X
  simp only [hF] at h
  exact h

end Algebra

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
