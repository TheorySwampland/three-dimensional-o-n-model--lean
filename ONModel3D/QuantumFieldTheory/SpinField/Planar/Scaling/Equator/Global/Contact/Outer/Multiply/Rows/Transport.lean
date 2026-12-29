module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Prepared
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Countable
import Mathlib.Tactic.Positivity

/-! A countable family of Hilbert tests determines transport of a
moving record. Thus sufficiently fine physical digits give exactly
the same transport as the corresponding full spin observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

namespace Rows

open Filter Matrix UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane (Bit block layer)
open scoped Matrix.Norms.L2Operator Topology

open Critical MeasureTheory TopologicalSpace
open UniqueCFT.Entropy.Kosaki (GermLimit projection_tendsto_of_dense)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Transport (record embed pulled_le)
open Recovery.Separation.Transfer (Square)
open Scaling.Selection.Letter.Packet.Field.Plane.Projection (represents)
open Equator.Plane.Bridge (Config)
open Equator.Plane.Bridge.Bits (table table_le)
open Entry.Reveal (seen seen_le digits_sup increasing)

theorem refine_projection {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SeparableSpace E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {J : E →ₗᵢ[ℝ] H} {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    {R : ℕ → ℕ → Submodule ℝ H} [∀ n l, (R n l).HasOrthogonalProjection]
    (hq : GermLimit J P Q)
    (hr : ∀ n x, Tendsto (fun l => (R n l).starProjection x)
      atTop (𝓝 ((Q n).starProjection x))) :
    ∀ᶠ k in depth, GermLimit J P (fun n => R n (k n)) := by
  let z := denseSeq E
  have hh : ∀ᶠ k in depth, ∀ j : ℕ, ∀ᶠ i in atTop,
      dist ((R i (k i)).starProjection (J (z j))) ((Q i).starProjection (J (z j))) <
        1 / ((i:ℝ)+1) := by
    refine eventually_countable_forall.mpr fun j => depth_tail
      (q := fun i l => dist ((R i l).starProjection (J (z j)))
        ((Q i).starProjection (J (z j))) < 1 / ((i:ℝ)+1)) (Eventually.of_forall fun i => ?_)
    exact (tendsto_iff_dist_tendsto_zero.mp (hr i (J (z j)))).eventually_lt_const (by positivity)
  filter_upwards [hh] with k hk
  intro u x hu
  refine projection_tendsto_of_dense (denseRange_denseSeq E) ?_ hu
  rintro _ ⟨j,rfl⟩
  apply tendsto_of_tendsto_of_dist (hq (x := z j) tendsto_const_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hk j] with i hi
  exact (dist_comm _ _).trans_le hi.le

variable {Ξ : Type*} {D : ℕ → MeasurableSpace Ξ} {B : MeasurableSpace Ξ}
    [ambient : MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]

theorem increasing_projection
    (hD : ∀ n, D n ≤ ambient) (hB : B ≤ ambient)
    (hm : Monotone D) (he : (⨆ n, D n) = B) (x : Lp ℝ 2 ρ) :
    Tendsto (fun n => (record ρ (hD n)).starProjection x) atTop
      (𝓝 ((record ρ hB).starProjection x)) := by
  have h : Square ρ (fun _ => ⇑x) x := by
    refine ⟨Lp.memLp x,fun _ => Lp.memLp x,?_⟩
    simp
  have hx := (increasing ρ hD hm he).project (X := x) (Z := fun _ => x)
    (Lp.memLp x) (fun _ => Lp.memLp x) h
  exact (Recovery.Plane.Transport.tendsto_iff (fun n => represents (hD n) x) (represents hB x)).mpr hx

variable {ν : ProbabilityMeasure Config} {μ : FieldLaw 2} {π : ℕ → Ξ → Config}
    {g : Ξ → Field 2} {F : ℕ → Config → Field 2} {A : Sites}

theorem transport_digits (r : Realization ρ ν.toMeasure μ π g F)
    {B : MeasurableSpace (Field 2)}
    (h : Transports ρ ν.toMeasure μ π g (fun n => seen ↑(A n)) B) :
    ∀ᶠ k in depth, Transports ρ ν.toMeasure μ π g
      (fun n => table (block (k n) (A n))) B := by
  let _ := instMeasurableSpaceField 2
  let _ := Recovery.Plane.Contact.real_separable μ
  let J : Set.Iic (instMeasurableSpaceField 2) := ⟨B,h.limit⟩
  let L (n l : ℕ) := pulled_le (r.mesh n) (table_le (block l (A n)))
  have hd (n : ℕ) (x : Lp ℝ 2 ρ) :
      Tendsto (fun l => (record ρ (L n l)).starProjection x) atTop
        (𝓝 ((record ρ (pulled_le (r.mesh n) (h.le n))).starProjection x)) := by
    refine increasing_projection (L n) _ ?_ ?_ x
    · exact fun _ _ hij => MeasurableSpace.comap_mono
        (Equator.Plane.Bridge.Bits.mono (Equator.Plane.block_mono hij (Finset.Subset.refl _)))
    · rw [← MeasurableSpace.comap_iSup,digits_sup]
  filter_upwards [refine_projection (R := fun n l => record ρ (L n l))
    (r.germ_limit (J := J) h) hd] with k hk
  exact r.transports (J := J) (fun n => table_le _) hk

end Rows

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
