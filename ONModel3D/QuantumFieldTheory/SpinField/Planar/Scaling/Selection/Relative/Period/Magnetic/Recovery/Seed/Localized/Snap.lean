module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Letter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Layout
import Mathlib.Tactic.Linarith

/-! Nearby snapped clouds share the same enlarged layout. Its physical grid is disjoint from the packed central letters at every sufficiently fine depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic.Short (Cloud region snap)
open Selection.Return.Local.Smooth (sites)
open Selection.Return.Local.Smooth.Grid (point_snap_tendsto)
open Cylinder (extent norm_le_extent)

variable {m p : ℕ}

def snapped (m i : ℕ) (z : Cloud k) : Cloud k :=
  fun t => ((width m : ℝ)^i)⁻¹ • embed (sites (snap m i z) t)

theorem snapped_limit (hb : 1 < (width m : ℝ)) (x : Cloud k) :
    Tendsto (fun i => snapped m i x) atTop (𝓝 x) := by
  have hh := point_snap_tendsto (show 1 < width m by exact_mod_cast hb) (region x)
  refine tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr fun a => ?_
  refine (tendsto_pi_nhds.mp hh (t,a)).congr fun d => ?_
  rw [snapped,Pi.smul_apply,smul_eq_mul,Selection.Return.Local.Smooth.Grid.point,
    div_eq_inv_mul]
  rfl

variable (h : Plan F q x j l)

include h in
theorem Plan.nearby {Y : ℕ → Cloud k} (ht : Tendsto Y atTop (𝓝 x)) :
    ∀ᶠ d in atTop, Plan F q (Y d) j l := by
  have hg : ∀ᶠ d in atTop, ∀ i, 1 + 2 * (scale F j).val < radius (Y d i) :=
    eventually_all.mpr fun i => ((Stress.Geometry.continuous_radius.tendsto _).comp
      (tendsto_pi_nhds.mp ht i)).eventually (lt_mem_nhds (h.spread.gap i))
  have ha : ∀ᶠ d in atTop, ∀ i t, i ≠ t → 2 * (scale F j).val < ‖Y d i - Y d t‖ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun t => ?_
    by_cases hi : i = t
    · exact .of_forall fun _ hh => (hh hi).elim
    exact (((tendsto_pi_nhds.mp ht i).sub (tendsto_pi_nhds.mp ht t)).norm.eventually
      (lt_mem_nhds (h.spread.apart i t hi))).mono fun _ hh _ => hh
  have hc : ∀ᶠ d in atTop, Covers F q (Y d) l :=
    eventually_all.mpr fun i => (((tendsto_pi_nhds.mp ht i).norm.add_const 1).const_mul
      (scale F l).val).eventually (gt_mem_nhds (h.covers i))
  filter_upwards [hg,ha,hc] with d hd he hf
  exact ⟨h.positive,h.upper,⟨hd,he⟩,hf⟩

def Plan.rounded (m d : ℕ) (_h : Plan F q x j l) : Cloud k :=
  if Plan F q (snapped m d x) j l then snapped m d x else x

theorem Plan.fit (m d : ℕ) :
    Plan F q (h.rounded m d) j l := by
  unfold rounded
  split
  · assumption
  exact h

theorem Plan.rounded_eq (hb : 1 < (width m : ℝ)) :
    (fun d => h.rounded m d) =ᶠ[atTop] fun d => snapped m d x :=
  (h.nearby (snapped_limit hb x)).mono fun _ hd => ite_eq_left hd

theorem Plan.converges (hb : 1 < (width m : ℝ)) :
    Tendsto (fun d => h.rounded m d) atTop (𝓝 x) :=
  (snapped_limit hb x).congr' (h.rounded_eq hb).symm

theorem Plan.coordinates (hb : 1 < (width m : ℝ)) (hp : F.ratio.val^p = (width m : ℝ)) :
    ∀ᶠ d in atTop, ∀ i, h.rounded m d i =
      (scale F (p*d)).val • embed (sites (snap m d x) i) := by
  filter_upwards [h.rounded_eq hb] with d hd i
  rw [hd,snapped,scale_val,pow_mul,hp]

include h in
theorem Plan.lattice {s : Fin k → Site} {d : ℕ} {D : Finset Site}
    (hx : ∀ i, x i = (scale F d).val • embed (s i))
    (hf : (scale F d).val * (extent D + q) ≤ q) :
    Function.Injective s ∧ Disjoint D (extentOf s) := by
  constructor
  · intro i t he
    exact (Fin.cons_injective_iff.mp h.spread.origin).2 (by rw [hx,hx,he])
  refine Finset.disjoint_left.mpr fun a ha hs => ?_
  obtain ⟨i,_,rfl⟩ := mem_image.mp hs
  have hh := h.spread.centers i
  rw [hx,norm_smul_of_nonneg (scale F d).property.le] at hh
  have hc := mul_le_mul_of_nonneg_left (norm_le_extent D ⟨s i,ha⟩) (scale F d).property.le
  rw [mul_add] at hf
  linarith only [h.upper,hf,hc,hh,mul_pos (scale F d).property h.positive,
    show 0 < (scale F j).val from (scale F j).property]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
