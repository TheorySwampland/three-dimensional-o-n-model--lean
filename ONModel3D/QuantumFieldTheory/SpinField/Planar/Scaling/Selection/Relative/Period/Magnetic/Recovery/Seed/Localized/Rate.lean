module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Decay
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A single strictly higher input makes the scaled product vanish, including the polynomial growth of the nilpotent coefficients. The power compensates three at the center and the magnetic weight at each remaining slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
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

open Selection.Return.Local.Response (Moves weigh lower)
open Selection.Return.Local.Pair (jetRead)
open Band (Spectrum)

variable (w : Neutral s) {n N : ℕ}
    (ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)


open Letter.Period.Magnetic.Short (Cloud region origin snap)
open Product (joint)
open Smooth (Available Label batch sites kernel)
open Selection.Return.Local.Response (Settles)
open Letter.Packet.Field.Low (Outer)
local notation "b" => (width m : ℝ)
variable {a M} {q : ℕ} {V : Spectrum s 3} {x : Cloud q}
    {he : Outer v} {z : Level s he 3} (p : Projection z)

open Speed.Depth.Radial.Magnetic.Word.Seed (power_zero)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)

variable {t : MvPowerSeries (Fin r) ℝ}

def price (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
    (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ) (t : MvPowerSeries (Fin r) ℝ) (q : ℕ) :=
  b^3 • ((a.eval M (t⁻¹))^q)

theorem drop (ha : Available s) (ht : constantCoeff t = b^(-Δ))
    (V₄ : Spectrum s 4) (hx : Function.Injective (origin x))
    {γ : Fin (q+1) → ℝ} (hγ : ∀ i, γ i ≤ 4) (hg : 3+Δ*q < ∑ i, γ i)
    (f : Fin (q+1) → Test) (hf : ∀ i, V₄.Above a M (γ i) (f i)) :
    Settles (fun d => (price a M t q)^d * Product.joint a M f (sites (snap m d (origin x)))) 0 := by
  let _ := Letter.Scalar.finite_ring a.drift M
  have hb := Smooth.base_one v
  have hp := zero_lt_one.trans hb
  obtain ⟨d,K,hx'⟩ := Letter.Period.Magnetic.Short.depth hb hx
  let ρ := residue a.drift M a.experiment.zero
  have hr : ρ (price a M t q) = b^(3+Δ*q) := by
    rw [price,map_smul,smul_eq_mul,map_pow,Pair.residue_eval,constantCoeff_inv,
      ht,Real.rpow_neg hp.le,inv_inv,Real.rpow_add hp,Real.rpow_mul hp.le,Real.rpow_natCast,
      Real.rpow_ofNat]
  refine power_zero ρ (residue_nil _ _ _) (z := price a M t q)
    (d := d) (γ := ∑ i, γ i) (by rw [hr]; exact Real.rpow_pos_of_pos hp _)
    hp (by rw [hr]; exact Real.rpow_lt_rpow_of_exponent_lt hb hg) ?_
  intro L
  obtain ⟨N,k,j,_,H,hH,h₁⟩ := Product.separated a M V₄ ha.1 hγ L K
  let P := ∏ i, Band.Path.amount v M k j (f i)
  have hP : 0 ≤ P := prod_nonneg fun _ _ => Band.Path.amount_nonneg ..
  refine ⟨N,H*P,mul_nonneg hH hP,?_⟩
  filter_upwards [hx'] with n hn
  exact (h₁ _ _ f hn.1 hn.2 hf).trans_eq (mul_right_comm ..)

theorem center_drop (ha : Available s) (ht : constantCoeff t = b^(-Δ))
    (hd : Δ ≤ 3) (hx : Function.Injective (origin x))
    (f : Fin q → Test) (hf : ∀ i, V.Above a M Δ (f i))
    (z : Test) (hz : V.Above a M 4 z) :
    Settles (fun d => (price a M t q)^d *
      Product.joint a M (Fin.cons z f : Fin (q+1) → Test) (sites (snap m d (origin x)))) 0 := by
  obtain ⟨V₄⟩ := ha.2 4 (by norm_num)
  obtain ⟨γ,hγ,hγ₄,hg⟩ := gap (a := a) (M := M) V₄ V
  let Γ : Fin (q+1) → ℝ := Fin.cons γ (fun _ => Δ)
  refine drop ha ht V₄ hx (γ := Γ) (fun i => Fin.cases hγ₄ (fun _ => hd.trans (by norm_num)) i)
    ?_ (Fin.cons z f) (fun i => Fin.cases (hg _ hz) (fun i => (hf i).enlarge hd V₄) i)
  simp only [Γ,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
