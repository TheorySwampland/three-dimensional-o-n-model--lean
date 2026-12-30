module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Real.Kelvin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Covariant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! A common small aperture keeps all other centers outside each
sphere in both the original and the inverted coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical MeasureTheory Filter Stress Finset
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Plane.Vertex (offPole Punctured invertObservation within_good good_within)
open Letter.Packet.Field.Annulus.Symmetry (mem_eigen fixedEigen)
open Equator.Rigid (normalizedKernel normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point radius)
open QFTInfra.CFT (inversion)
open Stress.Insertion.Radial (Eigen Lowest)
open Stress.Multiple.Expansion.Window (Block kelvin kelvin_acts)
open Stress.Shear.Net.Window (raw)
open Current.Lattice.Unique (Within regionSpace raw_mem)
open Recovery.Strong.Magnetic (info info_mono)
open scoped Classical RealInnerProductSpace Topology

variable {Q : FieldLaw 2} {Δ : ℝ} {q : ℕ} (u : Radial.System Q Δ)

local notation "G" => magneticExtension (normalizedKernel Q)
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
local notation "obs" => raw u.regular.products

open Current.SpinOne (inversion_nonzero inversion_twice inversion_injective)

/-- The exterior of the specified openings in both coordinate systems. -/
def outsideBoth (x : Fin q → Point 2) (R : Spacing) (J : Finset (Fin q)) : Set (Point 2) :=
  {y | y ≠ 0 ∧ ∀ j ∈ J, y ∈ remote (x j) R ∧ inversion y ∈ remote (inversion (x j)) R}

variable {x : Fin q → Point 2} {R : Spacing} {J K : Finset (Fin q)}

theorem outside_punctured : outsideBoth x R J ⊆ offPole := fun _ h => h.1

theorem outside_restrict (h : J ⊆ K) : outsideBoth x R K ⊆ outsideBoth x R J :=
  fun _ hy => ⟨hy.1,fun j hj => hy.2 j (h hj)⟩

theorem outside_invert {y : Point 2} (hy : y ∈ outsideBoth (inversion ∘ x) R J) :
    inversion y ∈ outsideBoth x R J := by
  refine ⟨inversion_nonzero hy.1,fun j hj => ⟨?_,?_⟩⟩
  · simpa only [Function.comp_apply,inversion_twice] using (hy.2 j hj).2
  rw [inversion_twice]
  exact (hy.2 j hj).1

def Openings (x : Fin q → Point 2) (R : Spacing) : Prop :=
  ∀ i, chamber (x i) R ⊆ outsideBoth x R (univ.erase i)

theorem Openings.subset (hx : Openings x R) {i : Fin q} (hi : i ∉ J) :
    chamber (x i) R ⊆ outsideBoth x R J :=
  (hx i).trans (outside_restrict fun j hj =>
    mem_erase.mpr ⟨fun he => hi (he ▸ hj),mem_univ j⟩)

private theorem eventually_openings (hx : Function.Injective x) (h₀ : ∀ i, x i ≠ 0) :
    ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ hr : 0 < r, Openings x ⟨r,hr⟩ := by
  suffices h : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), ∀ i, ∀ hr : 0 < r,
      chamber (x i) ⟨r,hr⟩ ⊆ outsideBoth x ⟨r,hr⟩ (univ.erase i) from
    h.mono fun _ hh hr i => hh i hr
  refine eventually_all.mpr fun i => ?_
  let P : ℝ × Point 2 := (0,x i)
  have hn : ∀ᶠ y : ℝ × Point 2 in 𝓝 P, y.2 ≠ 0 :=
    (continuous_snd.tendsto P).eventually (isOpen_ne.mem_nhds (h₀ i))
  have hg : ∀ᶠ y : ℝ × Point 2 in 𝓝 P, ∀ j ∈ univ.erase i,
      y.1 < Critical.Interaction.radius (y.2-x j) ∧
        y.1 < Critical.Interaction.radius (inversion y.2-inversion (x j)) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · subst j
      exact .of_forall fun _ h => ((mem_erase.mp h).1 rfl).elim
    have hp : ContinuousAt (fun y : ℝ × Point 2 => inversion y.2) P :=
      (UniqueCFT.Kelvin.inv_smooth (h₀ i)).continuousAt.comp (f := Prod.snd) (x := P) continuous_snd.continuousAt
    have h₁ := (Collision.radius_continuous.continuousAt.comp
      ((continuous_snd.continuousAt (x := P)).sub_const (x j))).tendsto
    have h₂ := (Collision.radius_continuous.continuousAt.comp (hp.sub_const (inversion (x j)))).tendsto
    have hne := hx.ne (Ne.symm hj)
    exact ((Filter.Tendsto.eventually_lt (continuous_fst.tendsto P) h₁
      (Collision.radius_pos (sub_ne_zero.mpr hne))).and
      (Filter.Tendsto.eventually_lt (continuous_fst.tendsto P) h₂
        (Collision.radius_pos (sub_ne_zero.mpr (inversion_injective.ne hne))))).mono fun _ h _ => h
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hn.and hg)
  filter_upwards [gt_mem_nhds hδ] with r hr hpos y hy
  have hd : (r,y) ∈ Metric.ball P δ := by
    change Critical.Interaction.radius (y-x i) < r at hy
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨by simpa only [P,dist_zero_right,Real.norm_of_nonneg hpos.le] using hr,
      by rw [dist_eq_norm]; exact (Collision.norm_le_radius _).trans_lt (hy.trans hr)⟩
  exact hball hd

theorem exists_openings (hx : Function.Injective x) (h₀ : ∀ i, x i ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : Spacing, R.val < ε ∧ Openings x R ∧ Openings (inversion ∘ x) R := by
  have h₁ := eventually_openings hx h₀
  have h₂ := eventually_openings (inversion_injective.comp hx) (fun i => inversion_nonzero (h₀ i))
  have h₃ := (h₁.and (h₂.and (gt_mem_nhds hε))).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  obtain ⟨r,⟨hr,hr',he⟩,hp⟩ := (h₃.and self_mem_nhdsWithin).exists
  exact ⟨⟨r,hp⟩,he,hr hp,hr' hp⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
