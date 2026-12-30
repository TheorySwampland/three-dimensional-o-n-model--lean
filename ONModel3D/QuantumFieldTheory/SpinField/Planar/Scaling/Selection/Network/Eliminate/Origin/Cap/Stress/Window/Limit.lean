module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Window.Compact
import Mathlib.Tactic.Linarith

/-! A compact window with separated supports reads the exterior correlation
of a bounded family of lattice inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Critical.Interaction (Scales)
open Equator.Rigid (Measured axialUnit)
open Planar.Stress.Fixed (Observable)
open Planar.Stress (position)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R A K : ℝ} {m : Mesh ν F p Q R} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {n : ℕ} {hν : IsFreeBoundaryState betaChi ν}

open Planar.Stress.Multiple.Expansion.Window (Block)
open Planar.Stress.Fixed (IsBoundedObservable)
open Collision (cell)

variable {b : Block}

theorem continuous_weighted {f : Config 2 b.n → ℝ}
    (h : ∀ x ∈ tsupport (weight b), ContinuousAt f x) :
    Continuous (fun x => weight b x * f x) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_cases hx : x ∈ tsupport (weight b)
  · exact (weight_continuous b).continuousAt.mul (h x hx)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp hx
    refine (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq (hz.mono fun y hy => ?_)
    change weight b y * _ = 0
    rw [hy,Pi.zero_apply,zero_mul]

variable (hS : IsRawField F) (hp : p ≠ 0) (hw : Measured ν F p)
    (hQ : Q ∈ clusterLaws ν F p) (hs : Scales Q Δ) (s : System Q Δ) (hΔ : 0 ≤ Δ)
    (hR : 0 < R) (hA : 0 ≤ A) (hX : Input m X A) (hU : (U : Filter ℕ) ≤ atTop)
    (c : Carrier hν m X U K Λ)
include hS hp hw hQ hs s hΔ hR hA hX hU c

theorem grid_limit (hf : ∀ x ∈ tsupport (weight b), Free₀ R x) (x : Config 2 b.n) :
    Tendsto (fun q : ℕ × Config 2 b.n =>
      grid hν b (m.spacing q.1) (X q.1) (cell (m.spacing q.1) ∘ q.2))
      ((U : Filter ℕ) ×ˢ 𝓝 x) (𝓝 (weight b x * Λ (monic b.l x))) := by
  have ha : Tendsto (fun i => (m.spacing i).val) (U : Filter ℕ) (𝓝 0) :=
    (show Tendsto _ atTop _ from m.vanishing).mono_left hU
  have ht := corner_limit (a := m.spacing) ha x
  by_cases hx : x ∈ tsupport (weight b)
  · exact ((weight_continuous b).continuousAt.tendsto.comp ht).mul
      (rounded_limit hS hp hw hQ hs s hΔ hR hA hX hU c b.l (hf x hx))
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hx)] with q hq
    change 0 = weight b (corner (m.spacing q.1) q.2) * _
    rw [hq, Pi.zero_apply,zero_mul]

theorem block_limit (hb : b.compact) (hf : ∀ x ∈ tsupport (weight b), Free₀ R x) :
    Tendsto (fun i => ∫ σ, X i σ * Point.Trim.sample F (axialUnit hν) (m.spacing i) b σ ∂ν.toMeasure)
      U (𝓝 (∫ x, weight b x * Λ (monic b.l x))) := by
  obtain ⟨B,_,hB⟩ := (weight_compact hb).isBounded.exists_pos_norm_le
  let L := closedBall (0 : Config 2 b.n) (B+1)
  let f (i : ℕ) (x : Config 2 b.n) :=
    grid hν b (m.spacing i) (X i) (cell (m.spacing i) ∘ x)
  have hmeas : ∀ᶠ i in (U : Filter ℕ),
      AEStronglyMeasurable (f i) volume ∧ ∀ x ∉ L, f i x = 0 := by
    have ha : Tendsto (fun i => (m.spacing i).val) atTop (𝓝 0) := m.vanishing
    filter_upwards [hU (ha.eventually_le_const zero_lt_one)] with i hi
    refine ⟨((measurable_of_countable (grid hν b (m.spacing i) (X i))).comp
      (Current.Lattice.Contact.measurable_cells (m := b.n) (m.spacing i))).aestronglyMeasurable,?_⟩
    intro x hx
    have hz : corner (m.spacing i) x ∉ tsupport (weight b) := by
      intro hy
      apply hx
      rw [mem_closedBall_zero_iff]
      have hl := norm_le_norm_sub_add x (corner (m.spacing i) x)
      rw [← dist_eq_norm,dist_comm] at hl
      exact hl.trans (by linarith only [hB _ hy,corner_near (m.spacing i) x,hi])
    change weight b (corner (m.spacing i) x) * _ = 0
    rw [image_eq_zero_of_notMem_tsupport hz,zero_mul]
  have hcont : Continuous (fun x => weight b x * Λ (monic b.l x)) :=
    continuous_weighted (fun x hx => c.monic_tendsto hS hp hw hQ hs s hΔ b.l
      (show Tendsto (fun y => y) (𝓝 x) (𝓝 x) from tendsto_id) (hf x hx).1 (hf x hx).2)
  have hz (x) (hx : x ∉ L) : weight b x * Λ (monic b.l x) = 0 := by
    have hn : x ∉ tsupport (weight b) := fun he =>
      hx (mem_closedBall_zero_iff.mpr ((hB x he).trans (le_add_of_nonneg_right zero_le_one)))
    rw [image_eq_zero_of_notMem_tsupport hn,zero_mul]
  refine (compact_limit (isCompact_closedBall _ _) hmeas hcont hz
    (fun x _ => grid_limit hS hp hw hQ hs s hΔ hR hA hX hU c hf x)).congr' ?_
  filter_upwards [hU hX.finite] with i hi
  exact (block_integral hν hS hb (m.spacing i) hi).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Window
end
