module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Compact

/-! A single magnetic remainder is negligible even after multiplying by the insertion volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup Outer)
open Letter.Period (StationaryCoordinates Neutral)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular)
open Band (Spectrum)
open Smooth (Label sites separated kernel batch)
open Product (indices groupedSeries joint)
open Letter.Period.Magnetic.Short (Scaled Cloud snap region origin snap_origin)
open Letter.Period.Magnetic.Short.Spin (Prepared label advances)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    (M : ℕ) (w : Neutral s) {q : ℕ} {α : ℝ} {V : Spectrum s 3}
    {p : Letter.Period.Magnetic.Short.Spin.Seed v} {t : MvPowerSeries (Fin r) ℝ}
    {x : Cloud q}

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "b" => (width m:ℝ)
local notation "ρ" => residue a.drift M a.experiment.zero
local notation "u" => (b^(3:ℝ) * (b^Δ)^q)

set_option maxHeartbeats 1200000

theorem drop (h : Prepared a V p t α) (hx : Function.Injective (origin x))
    {γ : Fin (q+1) → ℝ} (hγ : ∀ i, γ i ≤ 3) (hg : 3 + Δ*q < ∑ i, γ i)
    (f : Fin (q+1) → Test) (hf : ∀ i, V.Above a M (γ i) (f i)) :
    Tendsto (fun n => u^n * ρ (joint a M f (sites (snap m n (origin x))))) atTop (𝓝 0) := by
  have hb := Smooth.base_one v
  have hp := zero_lt_one.trans hb
  have hu : 0 < u := mul_pos (Real.rpow_pos_of_pos hp _) (pow_pos (Real.rpow_pos_of_pos hp _) _)
  have hg' : u < b^(∑ i, γ i) := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
    exact Real.rpow_lt_rpow_of_exponent_lt hb hg
  obtain ⟨d,K,hx'⟩ := Letter.Period.Magnetic.Short.depth hb hx
  obtain ⟨N,k,j,_,H,_,h₁⟩ := Product.separated a M V h.available.1 hγ
    (ρ).toLinearMap K
  let P := ∏ i, Band.Path.amount v M k j (f i)
  have ht := (Seed.rate_zero hp hu hg' N d).const_mul (H*P)
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [hx'] with n hn
  rw [norm_mul,Real.norm_of_nonneg (pow_pos hu _).le,Real.norm_eq_abs,mul_left_comm (H*P)]
  exact mul_le_mul_of_nonneg_left ((h₁ _ _ f hn.1 hn.2 hf).trans_eq
    (mul_right_comm ..)) (pow_pos hu _).le

theorem high (h : Prepared a V p t α) (hα : Δ < α) (hx : Function.Injective (origin x))
    (j : Fin r) (i : Fin q) (f : Fin q → Test)
    (hi : V.Above a M α (f i)) (hf : ∀ k, k ≠ i → V.Above a M Δ (f k)) :
    Tendsto (fun n => u^n * ρ (joint a M (Fin.cons (w.centered j) f : Fin (q+1) → Test)
      (sites (snap m n (origin x))))) atTop (𝓝 0) := by
  let γ (k : Fin q) := if k = i then α else Δ
  let Γ : Fin (q+1) → ℝ := Fin.cons 3 γ
  have hΓ (k) : Γ k ≤ 3 := by
    refine Fin.cases le_rfl (fun l => ?_) k
    change γ l ≤ 3
    unfold γ
    split
    · exact h.upper
    exact h.lower.trans h.upper
  have hg : 3 + Δ*q < ∑ k, Γ k := by
    have hh : (∑ _ : Fin q, Δ) < ∑ k, γ k := by
      refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,?_⟩
      · unfold γ
        split
        · exact h.lower
        exact le_rfl
      simpa only [γ,ite_true] using hα
    rw [Fin.sum_univ_succ]
    refine add_lt_add_right ?_ 3
    change Δ*q < ∑ k, γ k
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm] using hh
  refine drop M h hx hΓ hg _ fun k => ?_
  refine Fin.cases (Smooth.centered_above a M w V j) (fun l => ?_) k
  change V.Above a M (γ l) (f l)
  by_cases hl : l = i
  · subst l
    rw [show γ i = α from ite_eq_left rfl]
    exact hi
  rw [show γ l = Δ from ite_eq_right hl]
  exact hf l hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin.Kernel
end
