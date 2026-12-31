module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Cylinder

/-! At the joint scaling power each ordinary column can be replaced
by a finite table that agrees through a sufficiently high band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary

open Critical Reference Filter Finset
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Selection.Return.Local
open Smooth (Label totalEnergy kernel)
open Response (letterIntegral replace_limit siteRow discard_high letter_sub)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T : ℝ} {m r q : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "b" => (width m:ℝ)
local notation "τ" => residue a.drift M a.experiment.zero

theorem lighter {P : Fin q → Label s} {z : Fin q → space Q Δ}
    (hz : ∀ i, Represents (P i) (z i)) {f : ℕ → ℝ}
    (hf : Tendsto (fun n => (b^n)^(3*q) * f n) atTop (𝓝 0)) :
    Tendsto (fun n => (b^totalEnergy P)^n * f n) atTop (𝓝 0) := by
  have he : totalEnergy P ≤ ((3*q:ℕ):ℝ) := by
    refine (sum_le_sum (s := univ) (fun i _ => (hz i).low)).trans_eq ?_
    simp [mul_comm]
  have hb : 1 < b := one_lt_two.trans v.wide
  have hp := zero_lt_one.trans hb
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hf))
  rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (b^totalEnergy P)^n),
    Real.norm_of_nonneg (by positivity : 0 ≤ (b^n)^(3*q)),pow_right_comm b n]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (by positivity)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le hb.le he

theorem cylinder_limit (h : Smooth.Available s) (V : Band.Spectrum s T)
    (hT : ((3*q:ℕ):ℝ) < T) {P : Fin q → Label s} {z : Fin q → space Q Δ}
    (hz : ∀ i, Represents (P i) (z i)) (u : ∀ i, Table v T (P i).energy (z i))
    {x : Fin q → Site} (hx : Function.Injective x) :
    Tendsto (fun n => (b^totalEnergy P)^n * letterIntegral v (fun i => (u i).test.letter)
      (fun i => (width m)^n • x i)) atTop (𝓝 (τ (kernel a M P (siteRow x)))) := by
  let U (i) := letter (P i)
  let W (i) := (u i).test.letter
  let X (n : ℕ) (i : Fin q) : Site := (width m)^n • x i
  let F (f : Fin q → regular v.fixed) (n : ℕ) := (b^totalEnergy P)^n * letterIntegral v f (X n)
  refine replace_limit F U W (lattice a M h P hx) fun J i hi => ?_
  let f := J.piecewise W U
  let g := (insert i J).piecewise W U
  have hfg (j) (hj : j ≠ i) : f j = g j := (piecewise_insert_of_ne J W U hj).symm
  have hi₀ : Band.readings v T (Function.update f i (f i-g i) i) = 0 := by
    rw [Function.update_self,map_sub,show f i = U i from piecewise_eq_of_notMem _ _ _ hi,
      show g i = W i from piecewise_insert_self ..]
    exact sub_eq_zero.mpr (funext fun j => ((hz i).coordinate V j).trans
      ((u i).coordinate (hz i).eigen j).symm)
  refine (lighter hz (discard_high a M h V hT (Function.update f i (f i-g i)) hx i hi₀)).congr fun n => ?_
  change _ = (b^totalEnergy P)^n * letterIntegral v f (X n) -
    (b^totalEnergy P)^n * letterIntegral v g (X n)
  rw [← mul_sub,letter_sub f (X n) s g i hfg]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary
end
