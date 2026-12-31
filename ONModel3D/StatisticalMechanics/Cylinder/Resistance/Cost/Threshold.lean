module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost.Result
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost.Measured
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Geometry.Price
public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Density.Row

/-! From sparse diagonal failures to the resistance estimate for the
actual field law. Passing to the amplitudes preserves both the selected
representative and all terms of the energy. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost

open Sign (conduct interaction axis)
open Resistance.Geometry (Sparse rep)

variable {N : ℕ+} {H : ℕ} {β Z A : ℝ}

theorem threshold (hβ : 0 < β) (hH : 0 < H) (hZ : 0 < Z) (hA : 0 < A) :
    ∃ K > (0:ℝ), ∀ {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
      (p : Site →+ T) (h : ℝ), 0 < h → h ≤ 1 →
      (∀ (i : T) (s : ℕ), (Ghost.law N β p h).real
        {σ | ¬ Sparse H (fun u => conduct β p h σ (i+p u) (i+p u)) (Real.exp (-(Z*s)))} ≤
        A * Real.exp (-(16*Z*s))) →
      Radial.Resistance (Ghost.law N β p h) β h p (Sign.field β p h) (conduct β p h) K := by
  obtain ⟨C,hC,hprice⟩ := Geometry.price hβ H hH
  obtain ⟨K,hK,hres⟩ := result (5*H) hβ hZ hC hA
  refine ⟨K,hK,?_⟩
  intro T _ _ _ p h hh hu ht
  let X (σ : T → Spin N) (i : T) (u : Site) := conduct β p h σ (i+p u) (i+p u)
  let P (σ : T → Spin N) (i : T) := i + p (rep H (X σ i))
  let G (σ : T → Spin N) (i : T) (s : ℕ) := Sparse H (X σ i) (Real.exp (-(Z*s)))
  have hs := Sign.interaction_symm β p
  have hn := Sign.interaction_nonneg hβ.le p
  refine hres (Ghost.law N β p h) p h (Sign.field β p h) (conduct β p h) P G hh
    (fun σ => Sign.m_nonneg hs hn (fun _ => hh.le) (axis σ))
    (fun σ => Sign.M_nonneg hs hn (fun _ => hh.le) (axis σ))
    (fun σ => Sign.M_comm hs (axis σ)) (measurable_position N β h p H)
    (fun i _ => measurable_event N β h p i H _) ht ?_
  intro σ i n hg w
  have hgood : Sparse H (fun u =>
      Sign.M (interaction β p) (fun _ => h) |axis σ| (i+p u) (i+p u)) (Real.exp (-(Z*n))) := by
    rw [Sign.M_abs]
    exact hg
  have hc := hprice p h hh hu |axis σ| (abs_nonneg _) (axis_bound σ) i (Z*n)
    (mul_nonneg hZ.le (Nat.cast_nonneg _)) hgood w
  rw [Sign.m_abs,Sign.M_abs,← mul_assoc 4 Z] at hc
  exact hc

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Cost
