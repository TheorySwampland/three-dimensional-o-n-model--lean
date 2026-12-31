module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Component.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cut.Definition

/-! Choose one sign for each labelled component and leave the protected
sites unchanged. Labels unused by the exterior contribute a factor one
to the normalized average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit

open ShortArm.Flag (Bond)

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Finset Site}

def turn (U : Finset Site) (D : Finset Bond) (ε : ↥Λ → ℤˣ) (x : ↥Λ) :=
  if x.val ∈ U then 1 else ε (Component.rep D x)

theorem turn_in {U : Finset Site} {x : ↥Λ} (D : Finset Bond) (ε : ↥Λ → ℤˣ)
    (hx : x.val ∈ U) : turn U D ε x = 1 :=
  ite_eq_left hx

theorem turn_out {U : Finset Site} {x : ↥Λ} (D : Finset Bond) (ε : ↥Λ → ℤˣ)
    (hx : x.val ∉ U) : turn U D ε x = ε (Component.rep D x) :=
  ite_eq_right hx

theorem turn_eq {U : Finset Site} {x y : ↥Λ} {D : Finset Bond} (ε : ↥Λ → ℤˣ)
    (hx : x.val ∉ U) (hy : y.val ∉ U) (hd : Flag.conn D x.val y.val) :
    turn U D ε x = turn U D ε y := by
  rw [turn_out D ε hx,turn_out D ε hy,Component.rep_eq.mpr hd]

def avg (f : (I → ℤˣ) → ℝ) :=
  (Fintype.card (I → ℤˣ) : ℝ)⁻¹ * ∑ ε, f ε

theorem avg_mono {f g : (I → ℤˣ) → ℝ} (h : ∀ ε, f ε ≤ g ε) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε _ => h ε)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

theorem avg_nonneg {f : (I → ℤˣ) → ℝ} (h : ∀ ε, 0 ≤ f ε) : 0 ≤ avg f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun ε _ => h ε)

theorem avg_const_mul (c : ℝ) (f : (I → ℤˣ) → ℝ) :
    avg (fun ε => c * f ε) = c * avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_left_comm]

theorem avg_mul_const (f : (I → ℤˣ) → ℝ) (c : ℝ) :
    avg (fun ε => f ε * c) = avg f * c := by
  rw [avg,avg,← Finset.sum_mul,mul_assoc]

theorem avg_const (I : Type) [Fintype I] [DecidableEq I] (c : ℝ) :
    avg (fun _ : I → ℤˣ => c) = c := by
  rw [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne',one_mul]

theorem continuous_avg {Ω : Type*} [TopologicalSpace Ω] {f : Ω → (I → ℤˣ) → ℝ}
    (h : ∀ ε, Continuous (fun ω => f ω ε)) : Continuous (fun ω => avg (f ω)) :=
  continuous_const.mul (continuous_finsetSum _ fun ε _ => h ε)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Orbit
end
