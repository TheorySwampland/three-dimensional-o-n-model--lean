module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Nest
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Window.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Gram

/-! The constant experiment is the radial vacuum. Its lattice response
vanishes exactly at every mesh before a subsequence is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Stress.Shear.Positive (Magnetic)
open Stress.Shear.Net.Window (Atom empty empty_valid empty_radial interior_of_valid)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Dose.Neutral.Dipole (vacuum)

def one : Cell outside where
  n := 0
  color := Fin.elim0
  test := Fin.elim0
  inside i := Fin.elim0 i
  rule _ := 1
  continuous := continuous_const
  bound _ := by norm_num

theorem Chart.vacuum (g : Chart μ K Δ) : g.outer one = Dose.Neutral.Dipole.vacuum K Δ := by
  let b : Atom := ⟨empty,interior_of_valid empty_valid⟩
  have hs := square_of_bound μ (one.invert_bound Δ)
  have hv := g.local_value (one.inverted Δ) hs
  have hp : (g.localRow (one.inverted Δ) hs : Stress.Shear.Net.Space μ) =
      Stress.Shear.Net.Window.placed g.regular.products Δ 0 unit b := by
    apply Lp.ext
    refine (show _ =ᵐ[μ.toMeasure] (one.row.invert Δ).apply from hv).trans ?_
    refine EventuallyEq.trans ?_ (show _ =ᵐ[μ.toMeasure] (word b.val).apply from
      placed_word g.regular.products Δ b).symm
    exact Eventually.of_forall fun ω => (Fintype.prod_empty (ι := Fin 0)
      (fun i => ω (componentTest (N := 2) (empty.l i) (empty.f i)))).symm
  have hq : g.outer one = Stress.Shear.Net.Window.radial K Δ b.val :=
    Stress.Shear.Net.Packet.single
      (V := fun a : Atom => Stress.Shear.Net.Window.radial K Δ a.val)
      (Stress.Shear.Net.Window.placed_total g.regular g.moments Δ 0 unit)
      (Stress.Shear.Net.Window.reflected_isometry g.regular.products g.covariance 0 unit)
      (Stress.Shear.Net.Window.cross g.regular.products g.moments g.covariance g.conformal 0 unit)
      (g.localRow (one.inverted Δ) hs) b hp
  exact hq.trans (empty_radial g.conformal)

theorem centered (hS : IsRawField S) (g : Chart μ K Δ)
    {φ : ℕ → ℕ} {v : ℕ → Magnetic K Δ}
    (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v) (j : ℕ) :
    ⟪v j,vacuum K Δ⟫_ℝ = 0 := by
  have he := hr j (Finsupp.single one 1)
  rw [g.image_atom,one_smul,g.vacuum] at he
  apply tendsto_nhds_unique he
  refine tendsto_const_nhds.congr fun i => ?_
  simp only [form,LinearMap.comp_apply,pulse,observe_atom,one_smul]
  change (0:ℝ) = ∫ σ, (w (φ i) * (L (φ i)).probe G H (r (φ i)) σ) * 1 ∂(L (φ i)).state.toMeasure
  simp only [mul_one,integral_const_mul,Row.probe_centered,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
