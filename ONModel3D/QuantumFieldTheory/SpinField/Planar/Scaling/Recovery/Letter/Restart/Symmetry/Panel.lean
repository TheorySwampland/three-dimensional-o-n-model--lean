module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Grid.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Harmonic.Bump

/-! Use the same scalar height quantizer in all parent cells.
Moving every Gaussian bin by half its width has a uniform variation
cost, including after the harmonic approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open MeasureTheory StatisticalMechanics Filter NonGaussian Critical
open Stress.Fixed Stress.Fixed.Construction.Mesh.Root
open Quantize (Plan)
open Piece (Row Heights)
open Letter.Window (Near)
open Layer.Band (domain)
open Change (free factor)
open Metric
local notation "Ω" => SpinConfiguration 2

open UniqueCFT.Report (Law)
open Signed (Compatible)
open Layer.Match.Draw (variation)

variable {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    (P : Plan H (volume : Measure unitInterval))

def panel (q r : ℕ) : Group3 →* Signed (Row q r × Fin 2) where
  toFun g := Signed.pair (row q r g.1) g.2
  map_one' := by
    change Signed.pair (row q r 1) 1 = _
    rw [map_one]
    rfl
  map_mul' g h := by
    change Signed.pair (row q r (g.1*h.1)) (g.2*h.2) = _
    rw [map_mul]
    rfl

def report (q r : ℕ) : Group3 →* Equiv.Perm ((P.power (Piece.Index q)).Alphabet (Row q r × Fin 2)) where
  toFun g := Equiv.prodCongr (Equiv.arrowCongr (index q g.1) (Equiv.refl H))
    (Signed.action (Grid.reverse P.m) (Grid.involutive P.m) (panel q r g))
  map_one' := by
    rw [map_one,map_one,Prod.fst_one,map_one]
    rfl
  map_mul' g h := by
    rw [map_mul,map_mul,Prod.fst_mul,map_mul]
    rfl

def experiment (q r : ℕ) (m : ℝ) (x : Piece.Vector q r) :=
  Piece.table q r m (Bump.factor (Bump.radius q r) • x)

theorem experiment_measurable (q r : ℕ) (m : ℝ) (x : Piece.Vector q r) :
    Measurable (experiment q r m x) :=
  (Piece.continuous_table q r m).measurable.comp measurable_prodMk_left

theorem experiment_equivariant (q r : ℕ) (m : ℝ) (g : Group3)
    (x : Piece.Vector q r) (e : Heights q) :
    experiment q r m ((panel q r g).vector x) (e ∘ index q g.1) =
      (panel q r g).vector (experiment q r m x e) := by
  funext i
  simp only [experiment,Piece.table,Signed.vector_apply,Pi.smul_apply,smul_eq_mul]
  change Real.sqrt (m * (1 + (e (index q g.1 i.1.1) : ℝ))) * _ =
    _ * (Real.sqrt (m * (1 + (e (index q g.1 i.1.1) : ℝ))) * _)
  ring

def shifted (q r : ℕ) (m : ℝ) (x : Piece.Vector q r) :
    Law ((P.power (Piece.Index q)).Alphabet (Row q r × Fin 2)) :=
  ((P.power (Piece.Index q)).partition (Row q r × Fin 2)).law
    (Grid.measurable_bias P.m (experiment_measurable q r m x))

theorem shifted_distance (q r : ℕ) (m : ℝ) (x : Piece.Vector q r) :
    variation (shifted P q r m x) (Bump.channel (P.power (Piece.Index q)) r m x) ≤
      Quantize.Shift.constant (Row q r) * (2*(P.m:ℝ))⁻¹ := by
  let W := (P.power (Piece.Index q)).partition (Row q r × Fin 2)
  have he := experiment_measurable q r m x
  refine W.variation (Grid.measurable_bias P.m he) he ?_
  intro e
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (2*(P.m:ℝ))⁻¹)).mpr fun i => ?_
  rw [Pi.sub_apply,Grid.bias,experiment,sub_add_eq_sub_sub,sub_self,zero_sub,norm_neg,Real.norm_of_nonneg
    (by positivity)]

private theorem law_bound {U A : Type} [Fintype U] [Fintype A] (p : Law U)
    (F G : U → Law A) (b : ℝ) (h : ∀ u, variation (F u) (G u) ≤ b) :
    variation (p.bind F) (p.bind G) ≤ b := by
  refine le_trans ?_ ((p.mean_mono h).trans_eq (p.mean_const b))
  simp only [variation]
  rw [p.mean_sum _ (fun a u => |(F u).mass a - (G u).mass a|)]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Law.bind_mass,Law.bind_mass,← p.mean_sub]
  exact p.abs_mean_le _

theorem harmonic_close {q r : ℕ} {ν : ProbabilityMeasure Ω}
    (m : ℝ) (f : Row q r → RealTest) (l : ℕ) (s : ℝ)
    (c : Site) (L : ℕ) (V : Finset Site) {δ : ℝ}
    (hd : Quantize.Shift.constant (Row q r) * (2*(P.m:ℝ))⁻¹ ≤ δ) :
    (Bump.reader ν c L f (Harmonic.rule (shifted P q r m) l s)
      (Harmonic.continuous _ _ _)).Close
        (Bump.reader ν c L f (Harmonic.rule (Bump.channel (P.power (Piece.Index q)) r m) l s)
          (Harmonic.continuous _ _ _)) V δ := by
  intro v _ i _
  let μ := (free c L v).toMeasure
  refine (integral_mono ((Sensor.distance_test _ _ i).integrable μ)
    (integrable_const δ) ?_).trans_eq (by simp)
  intro σ
  let x := Bump.raw ν c L f i σ
  exact law_bound (Harmonic.trial l s x)
    (fun y => shifted P q r m (Harmonic.estimate s y))
    (fun y => Bump.channel (P.power (Piece.Index q)) r m (Harmonic.estimate s y))
    δ (fun _ => (shifted_distance P q r m _).trans hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
