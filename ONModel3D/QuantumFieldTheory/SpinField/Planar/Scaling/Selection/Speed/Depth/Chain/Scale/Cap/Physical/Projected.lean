module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height.Template
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Keep the exact projection of the outer templates in the first
wall. This permits a later small increase of the marking exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian MeasureTheory Filter Network
open Eliminate (low Label realize averaged)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside diagram diagram_bound remove_annular)
open Mobius.Table.Annular (kit)
open Diagram (Graph)
open Report.Gain.Joining.Spherical.Height (Lift lift)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ A a b : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ 44)]
    {s : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {c : κ → Label a b →₀ ℝ}

def Layout.Projected {ι : Type} [Fintype ι] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {u : OrthonormalBasis ι ℝ (sector s.system s.orthogonal 44)}
    {hν : IsFreeBoundaryState betaChi ν} (l : Layout hν S p s e u) : Prop :=
  Lift e s (averaged s.system s.orthogonal e l.d)
    (min (1/8) ((((3^l.a:ℕ):ℝ)^(44:ℝ))⁻¹))

theorem projected_ready (h : Flow.Preparation s e c)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hA : 4096 ≤ A) :
    ∀ᶠ B : ℕ in atTop, ∃ d₀ : κ → Outside →₀ ℝ,
      let d := averaged s.system s.orthogonal e d₀
      Lift e s d (min (1/8) (((B:ℝ)^(44:ℝ))⁻¹)) ∧
      Flow.Ready s e c d A B ∧ ∀ᶠ C : ℝ in atTop, 0 < C ∧ Diagram.Weight.Bound C (fun ω : Graph A B =>
        diagram (normalizedKernel Q) Δ (kit e c d) B ω.2.val) := by
  obtain ⟨M,hM,hc⟩ := remove_annular e hν hS hp hw hQ s.system h.radius h.project h.near
  filter_upwards [hc,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (A^2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with B hB hr hB₁
  have hb := zero_lt_one.trans_le hB₁
  obtain ⟨d₀,hfirst⟩ := lift e s hν hS hp hQ (show (0:ℝ) < 1/4 by norm_num)
    (show (1:ℝ)/4 < 1/2 by norm_num) (show (1:ℝ)/2 < 1 by norm_num)
    (show 0 < min (1/8) (((B:ℝ)^(44:ℝ))⁻¹) by positivity)
  let d := averaged s.system s.orthogonal e d₀
  have hd₀ : Lift e s d (min (1/8) (((B:ℝ)^(44:ℝ))⁻¹)) :=
    ⟨Eliminate.averaged_project s.system s.orthogonal e hfirst.project,
      Eliminate.averaged_near s.system s.orthogonal e hfirst.near,
      Eliminate.realize_turn s.system s.orthogonal e d₀⟩
  have hn := hd₀.near.trans (min_le_right _ _)
  rw [Real.rpow_ofNat] at hn
  obtain ⟨he,hg⟩ := Eliminate.dual_bound hn (inv_le_one_of_one_le₀ (one_le_pow₀ hB₁))
  have hd : Flow.Exterior s e d B :=
    ⟨hn,hd₀.equivariant,hg,(mul_le_mul_of_nonneg_left he (pow_pos hb _).le).trans_eq
      (mul_inv_cancel₀ (pow_pos hb _).ne')⟩
  obtain ⟨hg',hk⟩ := hB d hd.near
  obtain ⟨C₀,hC₀,hb'⟩ := diagram_bound (k := kit e c d) hν hS hp hw hQ s.system hM hA
    hr (fun hx hm => hk hx hm)
  refine ⟨d₀,hd₀,⟨h,hd,hA,hr,hg'⟩,?_⟩
  filter_upwards [eventually_ge_atTop C₀] with C hC
  refine ⟨hC₀.trans_le hC,fun ω => (hb' ω.1 ω.2.val ω.2.property).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀.le hC _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
