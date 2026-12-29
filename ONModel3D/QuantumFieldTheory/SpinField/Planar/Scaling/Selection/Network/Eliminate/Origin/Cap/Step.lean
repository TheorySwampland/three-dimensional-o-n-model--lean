module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Limit

/-! The terminal bound needs one active kernel for each history. The
kernel may come from any velocity that is rigid near the stored slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Multiple.Expansion.Window (Table)
open Thermal.Exclusion.Delete.Exterior
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {ι : Type} [Fintype ι]

/-- One further stress slot is inserted with an active kernel of total
mass at most `L/ρ`. Histories leaving the shell are not constrained. -/
def Inserts (L ρ : ℝ) (G : Shell.Slots → ℝ → ℝ) : Prop :=
  ∀ s, Shell.Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ K : Point 2 → Shell.Entry → ℝ,
    Packing.Active Shell.area Shell.fraction (L/ρ) s K ∧
      AEStronglyMeasurable (Packing.addOne (Shell.extend G) s t K) Shell.area ∧
      HasDerivAt (Shell.extend G s) (∫ y, Packing.addOne (Shell.extend G) s t K y ∂Shell.area) t

/-- Lattice samples of every history, moved together with the exterior
table, whose first derivatives insert one more slot. -/
def Moves (ν : ProbabilityMeasure Ω) (S : LatticeFamily) (z : Spacing → Spacing)
    (a : ℕ → Spacing) (r : ℕ → ℕ) (X : ℕ → Observable)
    (A : Table ι) (Δ R ρ L M : ℝ) : Prop :=
  ∃ G : Shell.Slots → ℝ → ℝ, Inserts L ρ G ∧
    ∀ s, Shell.Valid s → ∀ t ∈ Set.Icc (0:ℝ) 1,
      Samples ν S z a r X (move A Δ (ρ*R) t) s M (G s t)

theorem hierarchy_inserts {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M) :
    ∀ᶠ ρ : ℝ in atTop, ∀ (G : Shell.Slots → ℝ → ℝ) {l b : ℝ},
      0 ≤ l → 0 ≤ b → Inserts L ρ G →
      (∀ s, Shell.Valid s → |G s 0| ≤ Packing.density M s * l) →
      (∀ s, Shell.Valid s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |G s t| ≤ Packing.density M s * b) →
      |G [] 1| ≤ 2 * l := by
  let := Shell.area_finite
  obtain ⟨B, K, hg⟩ := Packing.geometry (E := Point 2)
    (by simp [QFTInfra.Foundation.Point]) Shell.area_le Shell.fraction_pos Shell.fraction_le
  let J := L * M * Packing.rate Shell.fraction B K
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * J)] with ρ hρ hJ
  intro G l b hl' hb hG hstart hrough
  have hδ : 0 ≤ L/ρ := div_nonneg hl hρ.le
  have hsmall : L / ρ * M * Packing.rate Shell.fraction B K ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hρ]
    change J ≤ (1 / 2) * ρ
    linarith only [hJ]
  have h : Packing.Hierarchy Shell.area Shell.fraction M (L / ρ) l b (Shell.extend G) := by
    refine ⟨fun s hs => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_⟩
    · by_cases hi : Shell.Inside s
      · rw [Shell.extend_eq hi, Real.norm_eq_abs]
        exact hstart s ⟨hs, hi⟩
      · simp only [Shell.extend, ite_eq_right hi, norm_zero]
        exact mul_nonneg (Packing.density_nonneg hm s) hl'
    · by_cases hi : Shell.Inside s
      · rw [Shell.extend_eq hi, Real.norm_eq_abs]
        exact hrough s ⟨hs, hi⟩ t ht
      · simp only [Shell.extend, ite_eq_right hi, norm_zero]
        exact mul_nonneg (Packing.density_nonneg hm s) hb
    · by_cases hi : Shell.Inside s
      · exact hG s ⟨hs, hi⟩ t ht
      have hz : Packing.addOne (Shell.extend G) s t (fun _ _ => 0) = fun _ => 0 := by
        ext y
        simp only [Packing.addOne, zero_smul, Finset.sum_const_zero]
      refine ⟨fun _ _ => 0, .of_forall fun y => ⟨?_, fun _ _ => rfl⟩, ?_, ?_⟩
      · simpa only [abs_zero, Finset.sum_const_zero] using hδ
      · rw [hz]
        exact aestronglyMeasurable_const
      · rw [hz, integral_zero]
        have he : Shell.extend G s = fun _ => 0 := by
          ext
          exact ite_eq_right hi
        rw [he]
        exact hasDerivAt_const _ _
  have hterminal := h.twice hg hm hδ hl' hb hsmall
  rwa [Shell.extend_eq Shell.empty_inside, Real.norm_eq_abs] at hterminal

/-- The bound of `limit` for an arbitrary active kernel. -/
theorem limit_moves (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C > (0:ℝ), ∀ᶠ ρ : ℝ in atTop,
      ∀ {a : ℕ → Spacing} {r : ℕ → ℕ} {X : ℕ → Observable} {μ : FieldLaw 2}
        {Δ R U : ℝ} {ι : Type} [Fintype ι] {A : Table ι},
        HasFieldLimit atTop (fun i => law ν S z (a i)) μ →
        Stress.ConformalLaw μ Δ → 0 < R → Tendsto r atTop atTop →
        Tendsto (fun i => (a i).val * (r i : ℝ)) atTop (𝓝 R) →
        0 ≤ U → (∀ᶠ i in atTop, prediction (X i) (r i) ≤ U) → A.compact →
        (∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → ρ*R < radius x ∧ x 0 ≠ 0) →
        Moves ν S z a r X A Δ R ρ L M → ∀ ε > (0:ℝ),
        ∃ᶠ i in atTop, |∫ σ, X i σ * read S z (a i) A σ ∂ν.toMeasure| ≤
          C * U * Cube.l2 μ.toMeasure A.value + ε := by
  obtain ⟨D,hD,hd⟩ := Stress.Fixed.Gap.Report.outside_control hν Current.bounded_twist
  obtain ⟨C,hC,hc⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  have hC' : Motion.WallCost C := hc
  refine ⟨2*C^2, by positivity, ?_⟩
  filter_upwards [hierarchy_inserts hL (mul_nonneg hC.le hM),
    eventually_gt_atTop (8192:ℝ)] with ρ hh hρ
  intro a r X μ Δ R U ι _ A hl hm hR hr ht hU hx hA hs hG ε hε
  obtain ⟨G,hi,hG⟩ := hG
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
      (by positivity) hi ?_ ?_
    · exact fun s h => (hG s h 0 ⟨le_rfl,zero_le_one⟩).initial
        hν hS hl hm hp hA hs hC hC' hr ha hU hx
    intro s h t h'
    have hcomp := move_compact A Δ (ρ*R) hA hs t
    have hout := move_support A Δ (ρ*R) hA hs hp h'
    refine (hG s h t h').rough hν hS hcomp (fun j k _ hj => hout j k hj)
      hC hC' hD hd hr ha hU hx ?_
    exact hb'.mono fun _ hi q hq => hi q hq _ hcomp (fun _ => rfl) (fun _ => rfl)
      (fun j k _ hj => hout j k hj) (hdom t h')
  have hterm := hG [] ⟨trivial,Shell.empty_inside⟩ 1 ⟨zero_le_one,le_rfl⟩
  rw [move_one A Δ (ρ*R) hA hs] at hterm
  exact hterm.terminal (hf.trans_eq (by ring)) hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
