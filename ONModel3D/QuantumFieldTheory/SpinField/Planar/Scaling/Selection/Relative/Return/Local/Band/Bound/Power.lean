module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Band.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Read

/-! Evaluate the moving row on the same finite stationary arc. The
result is a finite linear combination of controlled coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows

open Critical Reference MeasureTheory Module MvPowerSeries Finset
open Reference.Action Reference.Action.Series
open Letter.Packet Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Local.Control (Bound)
open UniqueCFT.Rigidity.Arc (Jet QuotientRing read_box)
open LocalTest (regular)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ T d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {z : Frame s T d} (p : Rows z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

def evaluatedDual (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) (i : EnergyIndex v T d) :
    Dual ℝ (regular v.fixed) :=
  ∑ b ∈ Jet.box (Fin r) M, L (a.eval M (monomial b 1)) • p.coefficient i b

theorem evaluatedDual_apply (L : Dual ℝ (QuotientRing (Fin r) a.drift M))
    (i : EnergyIndex v T d) (x : regular v.fixed) :
    p.evaluatedDual a M L i x = L (a.eval M (p.row i (embed x))) := by
  rw [read_box (a.eval M) (a.eval_tail M),evaluatedDual,LinearMap.sum_apply,map_sum]
  refine sum_congr rfl fun b _ => ?_
  have hm : a.eval M (monomial b 1) = ∏ j : Fin r, a.eval M (X j) ^ b j := by
    rw [monomial_eq',Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      c_eq_algebraMap,map_mul,AlgHom.commutes,map_prod,map_one,one_mul]
    simp only [map_pow]
  rw [LinearMap.smul_apply,hm,coefficient_apply,← Algebra.smul_def,map_smul,smul_eq_mul,smul_eq_mul]
  exact mul_comm _ _

theorem evaluatedDual_controlled (hT : 3 ≤ T) (hd : d ≤ T) (ho : Outer v T) (hi : Inner v T)
    (L : Dual ℝ (QuotientRing (Fin r) a.drift M)) (i : EnergyIndex v T d) :
    Controlled (p.evaluatedDual a M L i) := by
  have hb (b : Fin r →₀ ℕ) : Bound (fun x =>
      ‖L (a.eval M (monomial b 1)) • p.coefficient i b x‖) := by
    have h : Bound (fun x => ‖p.coefficient i b x‖) := p.controlled hT hd ho hi i b
    exact (h.smul (norm_nonneg _)).mono fun x => (norm_smul _ _).le
  change Bound (fun x => ‖p.evaluatedDual a M L i x‖)
  refine (Bound.sum (I := Jet.box (Fin r) M) (fun b _ => hb b)).mono fun x => ?_
  simp only [evaluatedDual,LinearMap.sum_apply,LinearMap.smul_apply]
  exact norm_sum_le _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Band.Rows
end
