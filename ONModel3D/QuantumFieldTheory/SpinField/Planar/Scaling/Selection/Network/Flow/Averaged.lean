module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Ready
import Mathlib.Tactic.Positivity

/-! Retain the actual group averages of the coefficient lists.
This is needed before taking the realized operators, for example
when forming the marked words in a truncated coefficient ring. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Critical NonGaussian MeasureTheory Filter
open Eliminate (low Label realize)
open Equator.Rigid (Measured normalizedKernel)
open Mobius.Table (Outside diagram diagram_bound remove_annular)
open Mobius.Table.Annular (kit)
open Diagram (Graph)
open ContinuousLinearMap (adjoint)

variable {Q : FieldLaw 2} {Δ a b A B : ℝ} {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ 44)] {s : Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {c : κ → Label a b →₀ ℝ}

open Eliminate (averaged averaged_project averaged_near realize_turn)

theorem Preparation.symmetrize (h : Preparation s e c) :
    Preparation s e (averaged s.system s.orthogonal e c) :=
  ⟨h.radius,averaged_project s.system s.orthogonal e h.project,
    averaged_near s.system s.orthogonal e h.near,realize_turn s.system s.orthogonal e c⟩

theorem Exterior.symmetrize {d : κ → Outside →₀ ℝ} (h : Exterior s e d B) (hB : 1 ≤ B) :
    Exterior s e (averaged s.system s.orthogonal e d) B := by
  have hp := pow_pos (zero_lt_one.trans_le hB) 44
  have hn := averaged_near s.system s.orthogonal e h.near
  obtain ⟨he,hg⟩ := Eliminate.dual_bound hn (inv_le_one_of_one_le₀ (one_le_pow₀ hB))
  exact ⟨hn,realize_turn s.system s.orthogonal e d,hg,
    (mul_le_mul_of_nonneg_left he hp.le).trans_eq (mul_inv_cancel₀ hp.ne')⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}

theorem Preparation.ready_averaged (h : Preparation s e c)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hw : Measured ν S p) (hQ : Q ∈ clusterLaws ν S p) (hA : 4096 ≤ A) :
    ∀ᶠ B : ℕ in atTop, ∃ d₀ : κ → Outside →₀ ℝ,
      let d := averaged s.system s.orthogonal e d₀
      Ready s e c d A B ∧ ∀ᶠ C : ℝ in atTop, 0 < C ∧ Diagram.Weight.Bound C (fun ω : Graph A B =>
        diagram (normalizedKernel Q) Δ (kit e c d) B ω.2.val) := by
  obtain ⟨M,hM,hc⟩ := remove_annular e hν hS hp hw hQ s.system h.radius h.project h.near
  filter_upwards [hc,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (A^2),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with B hB hr hB₁
  obtain ⟨d₀,hd₀⟩ := s.exterior e hν hS hp hQ hB₁
  let d := averaged s.system s.orthogonal e d₀
  have hd := hd₀.symmetrize hB₁
  obtain ⟨hg,hk⟩ := hB d hd.near
  obtain ⟨C₀,hC₀,hb⟩ := diagram_bound (k := kit e c d) hν hS hp hw hQ s.system hM hA
    hr (fun hx hm => hk hx hm)
  refine ⟨d₀,⟨h,hd,hA,hr,hg⟩,?_⟩
  filter_upwards [eventually_ge_atTop C₀] with C hC
  refine ⟨hC₀.trans_le hC,fun ω => (hb ω.1 ω.2.val ω.2.property).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀.le hC _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
