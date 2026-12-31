module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Panel
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-! Finite-panel convergence for positive letter marginals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference
open Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit.Moment (size price)
open Meet.Restart.Layer (supported_regular)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Reverse (Test Row normAt lift)
open LocalTest (regular)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {m k a n r : ℕ} {K : Channel (width m) A} {hk : K.push q = q}
    {I : Type*} {l : Filter I} {p : I → Letters A} {s : I → ℕ}
    {U : Ultrafilter I} {C d : ℝ}

open Meet.Taylor (table)
open Actual.Reverse (normAt_power normAt_nonneg)

structure Base (l : Filter I) (p : I → Letters A) (q : Letters A) : Prop where
  positive : ∀ i S x, 0 < entries (p i) S x
  limit : ∀ S x, 0 < entries q S x
  tendsto : ∀ S x, Tendsto (fun i => entries (p i) S x) l (𝓝 (entries q S x))

theorem Base.mean (h : Base l p q) {S : Finset Site}
    {f : I → (↥S → A) → ℝ} {g : (↥S → A) → ℝ} (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => (table (p i) (h.positive i) S).mean (f i)) l (𝓝 ((table q h.limit S).mean g)) :=
  tendsto_finsetSum univ fun x _ => (h.tendsto S x).mul (hf x)

theorem Base.norm (h : Base l p q) (hk' : 0 < k) {f : I → Test A n} {g : Test A n}
    (hf : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => normAt (p i) k (f i)) l (𝓝 (normAt q k g)) := by
  have ht : Tendsto (fun i => normAt (p i) k (f i) ^ k) l (𝓝 (normAt q k g ^ k)) := by
    simp only [normAt_power (h.positive _) hk',normAt_power h.limit hk']
    exact h.mean fun x => (hf x).abs.pow _
  have he := (Real.continuous_rpow_const (show 0 ≤ ((k:ℝ)⁻¹) by positivity)).continuousAt.tendsto.comp ht
  simpa only [Function.comp_def,Real.pow_rpow_inv_natCast (normAt_nonneg _ _ _) hk'.ne'] using he

theorem bounded_limit {f : I → ℝ} (hb : ∀ᶠ i in U, |f i| ≤ C) :
    ∃ b, Tendsto f U (𝓝 b) := by
  have hm : Set.Icc (-C) C ∈ U.map f :=
    hb.mono fun i hi => abs_le.mp hi
  obtain ⟨b,_,h⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨b,h⟩

theorem bounded_by_limit {f g : I → ℝ} (hb : ∀ᶠ i in U, |f i| ≤ g i)
    (hg : Tendsto g U (𝓝 C)) : ∃ b, Tendsto f U (𝓝 b) :=
  bounded_limit ((hb.and (hg.eventually (gt_mem_nhds (lt_add_one C)))).mono
    fun _ h => h.1.trans h.2.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
