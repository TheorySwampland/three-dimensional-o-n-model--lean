module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Reflected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Pulse.Dyadic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Bump

/-! A centered dipole has two equal-color terms. The placement of these
terms at a quarter of the window scale gives the original magnetic
observable in the field law, including its constant component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit

open Critical Critical.Interaction MeasureTheory Filter
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Multiple.Expansion.Window
open Stress.Shear.Net.Window (Atom interior_of_valid placed)
open Planar.Recovery.Layer.Match.Sphere (Row)
open Thermal.Bond.Single (Pulse)
open Thermal.Infrared hiding sample
open Equator.Rigid (normalizedLaw)

variable {Q : FieldLaw 2} {s t : Spacing}

def scaled (Δ : ℝ) (H : Thermal.Infrared.Dipole) (hg : Valid (Correlation.block H))
    (hs : s.val ≤ 1) (i : Fin 2) : Atom :=
  let w : Stress.Multiple.Expansion.Window.Word := ⟨2,![i,i],Correlation.block H,hg⟩
  ⟨w.block.place Δ s 0,interior_of_valid
    (scale_valid (Table.ofWords_valid (fun _ : Unit => w) (fun _ => 1)) Δ hs ())⟩

private theorem scaled_read (hm : Collision.HasProducts (normalizedLaw Q)) (X : Pulse)
    (hg : Valid (Correlation.block X.pair)) (hs : s.val ≤ 1)
    (hst : quarter.val * s.val = t.val) (Δ e : ℝ) (i : Fin 2) :
    ∀ᵐ ω ∂Q.toMeasure,
      pull Q (placed hm Δ 0 quarter (scaled Δ X.pair hg hs i)) ω =
        gain Q ^ 2 * Correlation.double (X.scale Δ e t).pair i ω := by
  have hr := placed_value hm (scaled Δ X.pair hg hs i) Δ
  let b : Block := ⟨2,![i,i],Correlation.block X.pair⟩
  change RealizesRow (((Read.block Q b).shrink Δ s).shrink Δ quarter) _ at hr
  rw [Row.shrink_shrink,show width quarter s = t from Subtype.ext hst] at hr
  filter_upwards [hr] with ω hw
  refine hw.trans ?_
  change (∏ j : Fin 2, gain Q * ω (componentTest (![i,i] j)
    (placeTest Δ t 0 (Correlation.block X.pair j)))) = _
  have he (f : RealTest) : placeTest Δ t 0 f = Pulse.leg Δ t f := by
    apply SchwartzMap.ext
    intro x
    change t.val^(Δ-3) * f (t.val⁻¹ • (x - 0)) = t.val^(Δ-3) * f (t.val⁻¹ • x)
    rw [sub_zero]
  rw [Fin.prod_univ_two]
  simp only [he,Correlation.block,Correlation.double,Pulse.scale,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem vacuum_read (hm : Collision.HasProducts (normalizedLaw Q)) (Δ : ℝ) :
    ∀ᵐ ω ∂Q.toMeasure, pull Q (placed hm Δ 0 quarter Read.empty) ω = 1 := by
  filter_upwards [placed_value hm Read.empty Δ] with ω hω
  let R := (Read.block Q Read.empty.val).shrink Δ quarter
  exact hω.trans (Fintype.prod_empty fun i : Fin 0 => gain Q * ω (componentTest (R.color i) (R.test i)))

theorem pair (hm : Collision.HasProducts (normalizedLaw Q)) (hQ : Collision.HasProducts Q)
    (X : Pulse) (hg : Valid (Correlation.block X.pair))
    (hs : s.val ≤ 1) (hst : quarter.val * s.val = t.val) (Δ e : ℝ) :
    (gain Q)^2 • (X.scale Δ e t).value hQ =
      (t.val^(-e) * X.gain) • ((∑ i : Fin 2,
        pull Q (placed hm Δ 0 quarter (scaled Δ X.pair hg hs i))) -
        ((gain Q)^2 * X.center) • pull Q (placed hm Δ 0 quarter Read.empty)) := by
  let Y i := pull Q (placed hm Δ 0 quarter (scaled Δ X.pair hg hs i))
  let E := pull Q (placed hm Δ 0 quarter Read.empty)
  let b := gain Q ^ 2 * X.center
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul ((gain Q)^2) ((X.scale Δ e t).value hQ),
    (X.scale Δ e t).value_ae hQ,
    Lp.coeFn_smul (t.val^(-e) * X.gain) ((∑ i, Y i) - b • E),
    Lp.coeFn_sub (∑ i, Y i) (b • E),Lp.coeFn_smul b E,
    Lp.coeFn_finsetSum Finset.univ Y,vacuum_read hm Δ,
    ae_all_iff.mpr (scaled_read hm X hg hs hst Δ e)] with ω h₀ hx h₁ hd hc hy he hp
  change ((gain Q)^2 • (X.scale Δ e t).value hQ : Thermal.Bond.Magnetic Q) ω =
    ((t.val^(-e) * X.gain) • ((∑ i, Y i) - b • E) : Thermal.Bond.Magnetic Q) ω
  change E ω = 1 at he
  change ∀ i, Y i ω = _ at hp
  rw [h₀,Pi.smul_apply,hx,h₁,Pi.smul_apply,hd,Pi.sub_apply,hc,Pi.smul_apply,he,hy,
    Finset.sum_apply,Correlation.read_sum]
  simp only [hp,← Finset.mul_sum,smul_eq_mul,b,Pulse.scale]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Unit
end
