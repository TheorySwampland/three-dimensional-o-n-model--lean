module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Deposit
import Mathlib.Tactic.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Approximation.Comparison
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A visit to a primary law controls every lattice width in a fixed
compact band. The field in magnetic units at the smallest scale
also gives a uniform lower bound at the larger scales. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Critical.Interaction hiding radius
open Equator.Quiet.Profile (width width_pos width_exp law_width grid scale_eq amp_pos)
open Equator.Quiet.Profile.Insertion (Frame)
open Selection.Speed (spacing)
open Stress.Fixed.Gap.Report (unit unit_pos)
open Stress.Fixed.Construction.Response (mesh)
open scoped Topology
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ}

theorem interval (G : Axis.Purity.Insert.Grid hν u t)
    (hQ : G.Q ∈ primaryLaws ν G.F G.p) {O : Set (FieldLaw 2)} (ho : O ∈ 𝓝 G.Q) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc 0 R,
      law ν G.F (probeUnit ν G.F G.p) (spacing (t i+s)) ∈ O := by
  have ht : Tendsto ((law ν G.F (probeUnit ν G.F G.p) ∘ spacing) ∘ t) atTop (𝓝 G.Q) := by
    refine G.limit.congr fun i => congrArg (law ν G.F (probeUnit ν G.F G.p))
      (show G.a i = spacing (t i) from Subtype.ext ?_)
    change (G.a i).val = exp (-(t i))
    rw [G.scale,exp_neg]
  by_contra! h
  obtain ⟨j,hj,he⟩ := exists_seq_forall_of_frequently h
  choose s hs hv using he
  obtain ⟨b,_,k,hk,hb⟩ := isCompact_Icc.tendsto_subseq hs
  have hu := hj.comp hk.tendsto_atTop
  have hr := primary_shift hν G.raw G.probe _ (G.speed.comp hu) _ hQ (ht.comp hu) _ _ hb
  obtain ⟨i,hi⟩ := (hr.eventually (show ∀ᶠ Q in 𝓝 G.Q, Q ∈ O from ho)).exists
  exact hv (k i) hi

theorem widths (G : Axis.Purity.Insert.Grid hν u t) (hQ : G.Q ∈ primaryLaws ν G.F G.p)
    {O : Set (FieldLaw 2)} (ho : O ∈ 𝓝 G.Q) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ i in atTop, ∀ n : ℕ, exp (t i) ≤ n → (n:ℝ) ≤ A*exp (t i) →
      law ν G.F (probeUnit ν G.F G.p) (mesh n) ∈ O := by
  filter_upwards [interval G hQ ho (log A)] with i hi n hn hl
  have hn' := (exp_pos _).trans_le hn
  have hs : log n - t i ∈ Icc 0 (log A) := by
    refine ⟨sub_nonneg.mpr ((le_log_iff_exp_le hn').mpr hn),sub_le_iff_le_add.mpr ?_⟩
    rw [log_le_iff_le_exp hn',exp_add,exp_log hA]
    exact hl
  have he := hi _ hs
  rw [show t i + (log n - t i) = log n by ring] at he
  rw [law_width (Nat.cast_pos.mp hn')]
  exact he

theorem price_unit (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C ≥ (1:ℝ), ∀ F : Frame, F.ν = ν → ∀ n : ℕ, exp F.t ≤ n →
      (unit ν n)⁻¹ ≤ C * F.cellUnit := by
  obtain ⟨C,hC,h⟩ := grid hν
  refine ⟨C,hC,?_⟩
  intro F he n hn
  have hu : width F.t ≤ n := Nat.ceil_le.mpr hn
  have hv := Stress.Fixed.Gap.Screen.Approximation.unit_mono hν hu
  have hh := (h F.t).1
  rw [scale_eq] at hh
  rw [Frame.cellUnit,he,div_eq_mul_inv]
  refine ((inv_anti₀ (unit_pos hν (width_pos F.t)) hv).trans hh).trans ?_
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (inv_anti₀ (pow_pos (exp_pos F.t) 3) (pow_le_pow_left₀ (exp_pos F.t).le (Nat.le_ceil _) 3))
      (inv_nonneg.mpr (amp_pos ν F.t).le)) (zero_le_one.trans hC)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
