module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Slot.Value

/-! The limit of the near sum at a fixed cutoff radius. At energy three it is the
neutral matrix, transported by the transfer of the mark and corrected by its
logarithmic derivative. -/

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
open UniqueCFT.Rigidity.Profile (Vector Cutoff site)
open Letter.Packet.Field.Low (Outer Inner)
open Smooth (Available Label columnLabel neutral insertionScale)

variable {a M} {T e : ℝ} {n : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    {w : Letter.Period.Neutral s} {u : Fin r → Jet ℂ n}

local notation "β" => ((width m:ℝ)^(3:ℝ))

/-- The inverse of the normalization of the neutral insertions. -/
def insertionUnscale (w : Letter.Period.Neutral s) (d : ℕ) (i l : Fin r) : MvPowerSeries (Fin r) ℝ :=
  C ((β^d)⁻¹) * ((1+w.increment)^d) i l

theorem scale_unscale (w : Letter.Period.Neutral s) (d : ℕ) (i l : Fin r) :
    ∑ q, insertionScale w d i q * insertionUnscale w d q l = if i = l then 1 else 0 := by
  let K := Smooth.insertionCorrection w
  let U := 1+w.increment
  have hK : K*U = 1 := mul_eq_one_comm.mp (Smooth.insertion_mul w)
  have hd : K^d*U^d = 1 := by
    induction d with
    | zero => rw [pow_zero,pow_zero,one_mul]
    | succ d ih => rw [pow_succ,pow_succ',mul_assoc,← mul_assoc K,hK,one_mul,ih]
  have hβ : β^d ≠ 0 := (pow_pos (Real.rpow_pos_of_pos (zero_lt_one.trans (Smooth.base_one v)) _) d).ne'
  have h : ∑ q, (K^d) i q * (U^d) q l = if i = l then 1 else 0 := by
    rw [← Matrix.mul_apply,hd,Matrix.one_apply]
  rw [← h]
  refine sum_congr rfl fun q _ => ?_
  have hc : (C (β^d) : R)*C ((β^d)⁻¹) = 1 := by rw [← map_mul,mul_inv_cancel₀ hβ,map_one]
  change C (β^d)*(K^d) i q*(C ((β^d)⁻¹)*(U^d) q l) = _
  linear_combination ((K^d) i q*(U^d) q l)*hc

/-- The transported matrix acting in one slot at a given cutoff exponent. -/
def slotMatrix (w : Letter.Period.Neutral s) (ψ : B →ₐ[ℝ] RealJet (n+1)) (γ : Fin r → Fin r → Jet ℂ n)
    (d : ℕ) (i q : Fin r) : Jet ℂ n :=
  ∑ l, (lower a M ψ (a.eval M (insertionUnscale w d i l))).val *
    (∑ j, γ l j * (lower a M ψ (a.eval M (insertionScale w d j q))).val +
      RealJet.dot n (ψ (a.eval M (insertionScale w d l q))))

theorem row_unscale (hi : Inner v) (V : Spectrum s T) (d : ℕ) (j : Band.EnergyIndex v T e) (l : Fin r) :
    ∑ j', rowTransfer (a := a) (M := M) V e d j j' * V.entry a M j' ((neutral p w l).input 0) =
      ∑ i, V.entry a M j ((neutral p w i).input 0) * a.eval M (insertionUnscale w d i l) := by
  let X (i : Fin r) := ∑ j', rowTransfer (a := a) (M := M) V e d j j' *
    V.entry a M j' ((neutral p w i).input 0)
  have hX (i : Fin r) : X i = a.eval M (rowAt V j d ((neutral p w i).input 0)) := by
    have h := rowAt_shift (a := a) (M := M) V j 0 d ((neutral p w i).input 0)
    rw [Nat.zero_add] at h
    rw [h]
    rfl
  have h₁ (i : Fin r) : V.entry a M j ((neutral p w i).input 0) =
      ∑ q, X q * a.eval M (insertionScale w d q i) := by
    have h := (neutral_shift (a := a) (M := M) p (w := w) hi 0 d i).scalar (rowAt V j d)
    rw [Nat.zero_add,rowAt_input] at h
    refine h.trans ?_
    rw [map_sum,map_sum]
    exact sum_congr rfl fun q _ => by rw [map_smul,smul_eq_mul,map_mul,hX,mul_comm]
  change X l = _
  simp only [h₁,sum_mul]
  rw [sum_comm]
  have h₂ (q : Fin r) : ∑ i, X q * a.eval M (insertionScale w d q i) *
      a.eval M (insertionUnscale w d i l) = X q * if q = l then 1 else 0 := by
    simp only [mul_assoc,← map_mul,← mul_sum,← map_sum]
    rw [scale_unscale]
    split
    · rw [map_one]
    · rw [map_zero]
  simp only [h₂,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]

variable {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)} (hu : Moves a M w ψ u)

include hu

theorem shift_limit (hi : Inner v) (V : Spectrum s T) {χ : Vector → ℝ} {ρ : ℝ} (hχ : Cutoff χ ρ)
    {Γ : Band.EnergyIndex v T e → Fin r → Jet ℂ n} (hΓ : ∀ j i, Settles
      (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt V j k) ((neutral p w i).input k)) (Γ j i))
    (d : ℕ) (j : Band.EnergyIndex v T e) (q : Fin r) : Settles
      (fun k => nearJet a M (lower a M ψ) w u χ k (rowAt V j (k+d)) ((neutral p w q).input (k+d)))
      (∑ j', (lower a M ψ (rowTransfer (a := a) (M := M) V e d j j')).val * ∑ i,
        ((lower a M ψ (a.eval M (insertionScale w d i q))).val * Γ j' i +
          RealJet.dot n (ψ (a.eval M (insertionScale w d i q))) *
            (lower a M ψ (V.entry a M j' ((neutral p w i).input 0))).val)) := by
  have h₁ := Settles.sum (J := univ) fun j' (_ : j' ∈ univ) => (Settles.sum (J := univ) fun i (_ : i ∈ univ) =>
    ((hΓ j' i).linear (LinearMap.mulLeft ℝ (lower a M ψ (a.eval M (insertionScale w d i q))).val)).add
      (Settles.const (RealJet.dot n (ψ (a.eval M (insertionScale w d i q))) *
        (lower a M ψ (V.entry a M j' ((neutral p w i).input 0))).val))).linear
      (LinearMap.mulLeft ℝ (lower a M ψ (rowTransfer (a := a) (M := M) V e d j j')).val)
  refine fun ℓ => (h₁ ℓ).congr fun k => congrArg ℓ ?_
  exact (nearJet_shift p hu hi V hχ k d j q).symm

omit hu in
/-- The limit at energy three acts through one matrix on the neutral labels. -/
theorem neutral_transport (h : Available s) (V : Spectrum s T) (γ : Fin r → Fin r → Jet ℂ n) (d : ℕ)
    (j : Band.EnergyIndex v T 3) (q : Fin r) :
    ∑ j', (lower a M ψ (rowTransfer (a := a) (M := M) V 3 d j j')).val * ∑ i,
        ((lower a M ψ (a.eval M (insertionScale w d i q))).val *
            (∑ l, (lower a M ψ (V.entry a M j' (w.centered l))).val * γ l i) +
          RealJet.dot n (ψ (a.eval M (insertionScale w d i q))) *
            (lower a M ψ (V.entry a M j' ((neutral p w i).input 0))).val) =
      ∑ i, (lower a M ψ (V.entry a M j ((neutral p w i).input 0))).val *
        slotMatrix w ψ γ d i q := by
  let Φ := Pair.jetRead a M (lower a M ψ)
  have hΦ (x : B) : (lower a M ψ x).val = Φ x := rfl
  let E (j : Band.EnergyIndex v T 3) (l : Fin r) := V.entry a M j ((neutral p w l).input 0)
  let D (l : Fin r) : Jet ℂ n := RealJet.dot n (ψ (a.eval M (insertionScale w d l q)))
  let κ (l : Fin r) : Jet ℂ n := Φ (a.eval M (insertionScale w d l q))
  let Y (l : Fin r) := ∑ i, γ l i * κ i + D l
  have hE (j) (l) : V.entry a M j (w.centered l) = E j l := (Smooth.neutral_entry a M p w h V j l).symm
  have h₁ (j') : ∑ i, (κ i * (∑ l, Φ (E j' l) * γ l i) + D i * Φ (E j' i)) = ∑ l, Φ (E j' l) * Y l := by
    simp only [Y,mul_add,sum_add_distrib,mul_sum]
    rw [sum_comm]
    congr 1
    · exact sum_congr rfl fun l _ => sum_congr rfl fun i _ => by ring
    · exact sum_congr rfl fun l _ => mul_comm _ _
  have h₂ (l : Fin r) : ∑ j', Φ (rowTransfer (a := a) (M := M) V 3 d j j') * Φ (E j' l) =
      ∑ i, Φ (E j i) * Φ (a.eval M (insertionUnscale w d i l)) := by
    simp only [← map_mul,← map_sum]
    exact congrArg Φ (row_unscale p (V.inside.low V.cutoff) V d j l)
  simp only [hE,hΦ]
  change ∑ j', Φ (rowTransfer (a := a) (M := M) V 3 d j j') *
    ∑ i, (κ i * (∑ l, Φ (E j' l) * γ l i) + D i * Φ (E j' i)) =
      ∑ i, Φ (E j i) * ∑ l, Φ (a.eval M (insertionUnscale w d i l)) * Y l
  simp only [h₁]
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm,sum_comm (s := univ (α := Fin r)) (t := univ (α := Fin r))]
  exact sum_congr rfl fun l _ => by rw [← sum_mul,← sum_mul,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
