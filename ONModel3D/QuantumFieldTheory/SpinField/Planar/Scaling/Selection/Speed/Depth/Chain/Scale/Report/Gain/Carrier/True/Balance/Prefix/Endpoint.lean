module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Folio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Argument

/-! Response coefficients depend only on the observed fibre. Summing a marked
response over the disclosure order leaves just the two endpoint reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open Recovery.Letter (Word)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open scoped Classical

variable {X I J : Type} [Fintype X]

theorem response_same (p : Law X) {u : X → I} {v : X → J} {x y : X}
    (h : ∀ z, u z = u x ↔ v z = v y) (n : ℕ) (D W : X → ℝ) :
    Fibre.response p u n D W x = Fibre.response p v n D W y := by
  have he (f : X → ℝ) : expect p u f x = expect p v f y := by
    simp only [expect_eq,weight,Meet.Prefix.collect,h]
  have hh (f : X → ℝ) : Fibre.raw p u D f x = Fibre.raw p v D f y := by
    ext j
    rw [Fibre.raw_coeff,Fibre.raw_coeff,he]
  exact congrArg (PowerSeries.coeff n)
    (congrArg₂ (fun g k : PowerSeries ℝ => g*k⁻¹) (hh W) (hh 1))

theorem response_sees (p : Law X) (u : X → I) (n : ℕ) (D W : X → ℝ) :
    Sees u (Fibre.response p u n D W) :=
  fun _ _ e => response_same p (fun _ => by rw [e]) n D W

variable {F C : Type} {N : ℕ}

theorem branch_telescope (p : Law (Word X N)) (μ : Schedule) (a : X → F) (c : X → C)
    (n : ℕ) (D W : Word X N → ℝ) (x : Word X N) :
    ∑ v ∈ box N, μ.change (box N) v (fun S => Fibre.response p (chart (branch a c S)) n D W x) =
      Fibre.response p (terminal c) n D W x - Fibre.response p (terminal a) n D W x := by
  rw [show (∑ v ∈ box N, μ.change (box N) v
      (fun S => Fibre.response p (chart (branch a c S)) n D W x)) = _ from
    μ.telescope (box N) (fun S => Fibre.response p (chart (branch a c S)) n D W x)]
  refine congrArg₂ (· - ·) (response_same p ?_ n D W) (response_same p ?_ n D W)
  · intro z
    simp [funext_iff,chart,branch,terminal]
  intro z
  simp [funext_iff,chart,branch,terminal,Subtype.property]

theorem response_end (p : Law X) (u : X → I) {a : X → J} {W : X → ℝ}
    (h : Sees a W) (n : ℕ) (D : X → ℝ) (x : X) :
    expect p u (fun z => Fibre.response p u n D W z - Fibre.response p a n D W z) x =
      if n = 0 then 0 else Fibre.response p u n D W x := by
  rw [expect_sub,expect_known p (response_sees ..)]
  cases n with
  | zero =>
    rw [Fibre.response_zero,Fibre.response_zero,
      show expect p a W = W from funext (expect_known p h),sub_self,ite_eq_left rfl]
  | succ n =>
    rw [response_known p h,show expect p u 0 x = 0 from expect_const p u 0 x,sub_zero,ite_eq_right
      (Nat.succ_ne_zero n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
