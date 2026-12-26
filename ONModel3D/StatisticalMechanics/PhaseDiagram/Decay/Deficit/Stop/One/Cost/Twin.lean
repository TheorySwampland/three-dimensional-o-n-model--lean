module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Cost.Input

/-! The two copies of a low factor cost its price squared, with at most one strong mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One

open MeasureTheory Finset Matrix Ladder Endpoint Schatten
open Ladder.Insert (Scale)
open Walk (Entry)
open Report (Record)
open scoped Classical

open Joint (Mark Layout)
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
  {T : Walk μ K} {S : Low.Stop T} {s w u p δ b C : ℝ}
  {Λ : Scale ↥(slab s w R)}
  {B : Column S ↥(slab s w R)}

open Joint (LowSplit)
open Joint.LowSplit (power rate fractionPower)
variable {d : ℕ} {A D E a c z η : ℝ}

theorem twin_price {x y t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ c) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hη : 0 ≤ η) :
    x * x * (2*t) + x*y*(2*η) ≤ 2*c^2*t + 2*c*η*y := by
  refine add_le_add ?_ ?_
  · have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx hx' 2) ht
    linarith
  · have h₁ := mul_le_mul_of_nonneg_right hx' (mul_nonneg hy hη)
    linarith

theorem double_marked (hA : 1 ≤ A) (d : ℕ) [NeZero d] [NeZero (d+d)]
    (hd : 2 ≤ d) (hd' : d+d ≤ 6) :
    ∃ D > 0, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m R ℓ : ℕ}
      {T : Walk μ K} {S : Low.Stop T} {s w p δ b c : ℝ}
      {Λ : Scale ↥(slab s w R)} {B : Column S ↥(slab s w R)},
      Λ.A = A → Control B m J ℓ Λ p δ b c →
      ∀ {a : ℝ} {ι : Type} [Fintype ι] {P : LowSplit S B.Q B.site m Λ p δ b a},
      (∀ U : Mark R, Nonempty (P.Package ℓ d U ι c)) →
      ∀ {C : ℝ}, 0 ≤ C → Masked B m J Λ p δ b C →
      Charged B m J Λ p δ b (D * Lift.price Λ * c^2 * C) (B.double d) := by
  obtain ⟨D,hD,h⟩ := Charge.twin hA d hd'
  have hn : 0 < ((d+d).choose d : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  refine ⟨18*D*((d+d).choose d : ℝ),by positivity,?_⟩
  intro Ω _ μ K J m R ℓ T S s w p δ b c Λ B hΛ hc a ι _ P hP C hC hm U
  obtain ⟨X⟩ := hP U
  have hp : 0 < p := zero_lt_one.trans_le hc.moment
  have hb : 0 ≤ b := zero_le_one.trans hc.bound
  have hc' := hc.nonneg
  have hv := Lift.price_pos Λ
  let η := 2 * 4^(δ/2) * C
  have hη : 0 ≤ η := by unfold η; positivity
  have hη' : η ≤ 8*C := mul_le_mul_of_nonneg_right hc.layout.price hC
  obtain ⟨x,hx,hz⟩ := hm
  have hm' : Masked B m J Λ p δ b C := ⟨x,hx,hz⟩
  have hy := (((hx U).scale hp (by positivity : 0 ≤ 2*c^2)).add hc.moment
    (X.localCost.scale hp (by positivity : 0 ≤ 2*c*η))).scale hp
      (by positivity : 0 ≤ D * Lift.price Λ * ((d+d).choose d : ℝ))
  have hcost : D * Lift.price Λ * ((d+d).choose d : ℝ) * (2*c^2*C + 2*c*η*c) ≤
      18*D*((d+d).choose d : ℝ) * Lift.price Λ * c^2 * C := by
    have hq := mul_le_mul_of_nonneg_right hη'
      (show 0 ≤ D * Lift.price Λ * ((d+d).choose d : ℝ) * c^2 by positivity)
    linarith only [hq]
  have h₀ := h hΛ hc.layout.rank (by unfold fractionPower; norm_num)
    (by unfold fractionPower; norm_num) (Joint.Layout.speed hd') (by unfold LowSplit.rate; norm_num)
    S.le X.control.parts (X.twin hd) (B.adds_double d) B.input_symmetric B.input_known
    (η := fun _ => η) (hm'.bands hc.layout) (hm'.unmarked hc.layout) (hz U)
  refine ⟨_,hy.mono hb hcost,h₀.congr (fun _ _ _ => rfl) fun ξ => ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (twin_price (X.plain.nonneg ξ) (X.unmarked_le ξ) (X.localCost.nonneg ξ)
      ((hx U).nonneg ξ) hη) (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.One
end
