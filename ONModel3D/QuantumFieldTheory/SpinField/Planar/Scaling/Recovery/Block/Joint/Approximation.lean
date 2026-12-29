module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Setting
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Convergence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Realizing a regional magnetic reading on the original spins

At each mesh choose a local unit test within a vanishing tolerance
of the least mean square error. Every fixed cylinder is available
after clipping to the unit interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open Strong.Mesh (field)
open Strong.Magnetic (info info_le)
open Cell (information)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

open Union.Extend (Match)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    (hS : IsRawField S) (hp : ∀ n, Measurable (π n))
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))

theorem mean_of_square {f : ℕ → Ξ → ℝ} {g : Ξ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ρ) (hg : MemLp g 2 ρ) (hc : Match ρ f g) :
    Tendsto (fun n => ∫ ξ, |f n ξ - g ξ| ∂ρ) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => abs_nonneg _),?_⟩
  intro ε he
  unfold Match at hc
  filter_upwards [hc.eventually_lt_const (sq_pos_of_pos he)] with n hn
  have hh := StatisticalMechanics.Stiffness.Stem.sq_integral_le ((hf n).sub hg).abs
  simp only [Pi.abs_apply,Pi.sub_apply,sq_abs] at hh
  exact (le_abs_self _).trans_lt ((sq_lt_sq.mp (hh.trans_lt hn)).trans_eq (abs_of_pos he))

theorem unit_memLp {A : Type*} [MeasurableSpace A] {τ : Measure A} [IsFiniteMeasure τ]
    {X : A → ℝ} (hx : Measurable X) (hX : ∀ ξ, X ξ ∈ Set.Icc (0:ℝ) 1) : MemLp X 2 τ :=
  MemLp.of_bound hx.aestronglyMeasurable 1
    (.of_forall fun ξ => (Real.norm_of_nonneg (hX ξ).1).trans_le (hX ξ).2)

private theorem clip {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (y : ℝ) :
    (max 0 (min 1 y) - x)^2 ≤ (y - x)^2 := by
  apply sq_le_sq.mpr
  rcases le_total y 0 with h|h
  · rw [max_eq_left ((min_le_right _ _).trans h),abs_of_nonpos (sub_nonpos.mpr hx.1),
      abs_of_nonpos (sub_nonpos.mpr (h.trans hx.1))]
    exact neg_le_neg (by linarith only [h])
  rw [max_eq_right (le_min zero_le_one h)]
  rcases le_total y 1 with hy|hy
  · rw [min_eq_right hy]
  rw [min_eq_left hy,abs_of_nonneg (sub_nonneg.mpr hx.2),
    abs_of_nonneg (sub_nonneg.mpr (hx.2.trans hy))]
  linarith only [hy]

include hS hp hG hg ht

theorem approximate {U : Set (Point 2)} {X : Field 2 → ℝ}
    (hx : Measurable[info U] X) (hX : ∀ ω, X ω ∈ Set.Icc (0:ℝ) 1) :
    ∃ W : ℕ → Ω → ℝ, (∀ n, Measurable[information (location (a n) ⁻¹' U)] (W n)) ∧
      (∀ n σ, W n σ ∈ Set.Icc (0:ℝ) 1) ∧
      Match ρ (fun n ξ => W n (π n ξ)) (X ∘ G) := by
  let T (n : ℕ) := {w : Ω → ℝ // Measurable[information (location (a n) ⁻¹' U)] w ∧
    ∀ σ, w σ ∈ Set.Icc (0:ℝ) 1}
  have hne (n : ℕ) : Nonempty (T n) :=
    ⟨⟨fun _ => 0,measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩⟩
  let err (n : ℕ) (w : T n) := ∫ ξ, (w.val (π n ξ) - X (G ξ))^2 ∂ρ
  have hall (n : ℕ) : ∃ w : T n, err n w < (⨅ v, err n v) + 1 / (n + 1 : ℝ) :=
    let _ := hne n
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose W hW using hall
  refine ⟨fun n => (W n).val,fun n => (W n).property.1,fun n => (W n).property.2,?_⟩
  have hm := unit_memLp (τ := μ.toMeasure) (hx.mono (info_le U) le_rfl) hX
  have htG : MeasurePreserving G ρ μ.toMeasure := ⟨hG,hg⟩
  let F n := field S z (a n)
  have hF (n) : Measurable (F n) := (lattice_scaled hS z (a n)).1
  refine tendsto_order.mpr ⟨fun _ he => .of_forall fun _ =>
    he.trans_le (integral_nonneg fun _ => sq_nonneg _),?_⟩
  intro ε he
  have hd : 0 < ε/8 := by positivity
  obtain ⟨Y,hY,hy⟩ := Strong.Exterior.dense μ hx hm hd
  have hmY := hY.memLp μ.toMeasure
  have htY := hY.converges (F := fun n => F n ∘ π n) (fun n => (hF n).comp (hp n)) hG ht
  have heY := Strong.Extension.transport htG hmY hm
  simp_rw [← sq_abs (X _ - Y _), abs_sub_comm (X _) (Y _), sq_abs] at hy
  have hl (n) : Measurable[information (location (a n) ⁻¹' U)] (Y ∘ F n) :=
    Cell.measurable_local (hY.continuous.measurable.comp (hF n))
      (Strong.Magnetic.local_lattice hS z (a n) hY.measurable)
  let V (n : ℕ) : T n := ⟨fun σ => max 0 (min 1 (Y (F n σ))),
    measurable_const.max (measurable_const.min (hl n)),
    fun _ => ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩⟩
  have ht' : Tendsto (fun n : ℕ => 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [htY.eventually_lt_const hd,ht'.eventually_lt_const hd] with n hn hn'
  have hu := hY.memLp (ρ.map (F n ∘ π n)) |>.comp_measurePreserving
    (show MeasurePreserving (F n ∘ π n) ρ _ from ⟨(hF n).comp (hp n),rfl⟩)
  have hv := hm.comp_measurePreserving htG
  have hq := Strong.Coupling.chain hu (hmY.comp_measurePreserving htG) hv hv
  simp only [Function.comp_apply,sub_self,zero_pow (by decide : 2 ≠ 0),
    integral_zero,add_zero] at hq hn
  have htV : err n (V n) ≤ ∫ ξ, (Y (F n (π n ξ)) - X (G ξ))^2 ∂ρ :=
    integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (hu.sub hv).integrable_sq
      (.of_forall fun _ => clip (hX _) _)
  have hi := ciInf_le (f := err n) ⟨0,by
    rintro _ ⟨w,rfl⟩
    exact integral_nonneg fun _ => sq_nonneg _⟩ (V n)
  refine (hW n).trans ?_
  refine lt_of_le_of_lt (add_le_add (hi.trans (htV.trans hq)) le_rfl) ?_
  rw [heY]
  linarith only [hn,hn',hy,he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
