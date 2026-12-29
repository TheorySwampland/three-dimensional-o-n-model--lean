module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Hierarchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Construction (ExteriorWallBound)
open Stress.Fixed.Gap.Report (Outside)
open Stress.Multiple.Expansion.Window (Table)
open Thermal.Exclusion.Delete.Exterior
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {r : ℕ → ℕ} {X : ℕ → Observable} {C D M U B R : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Shell.Slots} {v : ℝ}

/-- The shell is sampled at each positive separation scale. The velocity
and the active stress share the same chart for every insertion history. -/
def MotionLaw (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (r : ℕ → ℕ) (X : ℕ → Observable)
    (A : Table ι) (Δ R ρ M : ℝ) : Prop :=
  ∃ G : Shell.Slots → ℝ → ℝ, ∀ s, Shell.Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1,
    Samples ν S z a r X (move A Δ (ρ*R) t) s M (G s t) ∧
    ∃ Y : Point 2 → Stress.Tensor, Shell.Flow.Physical G s ρ t Y ∧
      HasDerivAt (G s) (∫ y, Shell.Flow.work Y (Shell.Flow.field (Packing.sites s) ρ t) y) t

/-- Only the rough bound uses the number of windows and the common
envelope. The final constant comes from two inner wall comparisons. -/
theorem limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hM : 0 ≤ M) :
    ∃ L > (0:ℝ), ∀ᶠ ρ : ℝ in atTop,
      ∀ {a : ℕ → Spacing} {r : ℕ → ℕ} {X : ℕ → Observable} {μ : FieldLaw 2}
        {Δ R U : ℝ} {ι : Type} [Fintype ι] {A : Table ι},
        HasFieldLimit atTop (fun i => law ν S z (a i)) μ →
        Stress.ConformalLaw μ Δ → 0 < R → Tendsto r atTop atTop →
        Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R) →
        0 ≤ U → (∀ᶠ i in atTop, prediction (X i) (r i) ≤ U) → A.compact →
        (∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → ρ*R < radius x ∧ x 0 ≠ 0) →
        MotionLaw ν S z a r X A Δ R ρ M → ∀ ε > (0:ℝ),
        ∃ᶠ i in atTop, |∫ σ, X i σ * read S z (a i) A σ ∂ν.toMeasure| ≤
          L * U * Cube.l2 μ.toMeasure A.value + ε := by
  obtain ⟨D,hD,hd⟩ := Stress.Fixed.Gap.Report.outside_control hν Current.bounded_twist
  obtain ⟨C,hC,hc⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  have hC' : Motion.WallCost C := hc
  refine ⟨2*C^2, by positivity, ?_⟩
  filter_upwards [hierarchy_physical (mul_nonneg hC.le hM),
    eventually_gt_atTop (8192:ℝ)] with ρ hh hρ
  intro a r X μ Δ R U ι _ A hl hm hR hr ht hU hx hA hs hG ε hε
  obtain ⟨G,hG⟩ := hG
  have hp : 0 < ρ*R := mul_pos (by linarith) hR
  have ha : ∀ᶠ i in atTop, 16 * ((a i).val * ((256*r i:ℕ) : ℝ)) < ρ*R/2 := by
    have hs' : 4096 * R < ρ * R / 2 := by
      linarith only [mul_lt_mul_of_pos_right hρ hR]
    filter_upwards [(ht.const_mul (4096:ℝ)).eventually_lt_const hs'] with i hi
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact lt_of_eq_of_lt (by ring) hi
  obtain ⟨g,hg,hdom⟩ := envelope A Δ (ρ*R) hA hs hp
  obtain ⟨b,hb,hb'⟩ := uniform hν hS hl ha A hg
  have hf : |G [] 1| ≤ 2 * (C^2 * U * Cube.l2 μ.toMeasure A.value) := by
    refine hh G (b := D*C*U*b) (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
      (by positivity) (fun s h t h' => (hG s h t h').2) ?_ ?_
    · exact fun s h => (hG s h 0 ⟨le_rfl,zero_le_one⟩).1.initial
        hν hS hl hm hp hA hs hC hC' hr ha hU hx
    intro s h t h'
    have hcomp := move_compact A Δ (ρ*R) hA hs t
    have hout := move_support A Δ (ρ*R) hA hs hp h'
    refine (hG s h t h').1.rough hν hS hcomp (fun j k _ hj => hout j k hj)
      hC hC' hD hd hr ha hU hx ?_
    exact hb'.mono fun _ hi q hq => hi q hq _ hcomp (fun _ => rfl) (fun _ => rfl)
      (fun j k _ hj => hout j k hj) (hdom t h')
  have hterm := (hG [] ⟨trivial,Shell.empty_inside⟩ 1 ⟨zero_le_one,le_rfl⟩).1
  rw [move_one A Δ (ρ*R) hA hs] at hterm
  exact hterm.terminal (hf.trans_eq (by ring)) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
