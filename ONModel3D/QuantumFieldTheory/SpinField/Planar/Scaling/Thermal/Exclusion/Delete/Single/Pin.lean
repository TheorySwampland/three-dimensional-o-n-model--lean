module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Tilt

/-! Two consequences of the same orthogonal pinning estimate. With an
ordinary test one can remove the cut. With a missing-sign test one can
put the cut bonds back. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)
open Thermal.Ring (inner radius)
open Thermal.Ring.Lattice (band coupling state)
open Wall (Geometry)

open Stress.Fixed.Construction.WallGate
open Stress.Fixed.Construction.WallGate.Angle (start stop)
open NonGaussian (betaChi)
open LayerBridge.Twist
open Ring.Endpoint (spin continuous_spin)

open Stress.Fixed.Construction.Visible.Cut (boundary)
open Current (standardCurvature)

variable {Λ S T : Finset Site} {D : Finset LatticeBond} {J : LatticeBond → ℝ}
  {B K n : ℕ} {p : Wall.Pair} {C b : ℝ}

theorem erase_nonneg (hJ : 0 ≤ J) (D : Finset LatticeBond) : 0 ≤ erase J D :=
  fun f => ite_nonneg le_rfl (hJ f)

theorem erase_le (hJ : 0 ≤ J) (D : Finset LatticeBond) : erase J D ≤ J := by
  intro f
  unfold erase
  split
  · exact hJ f
  · exact le_rfl

theorem separates (hd : Disjoint S T) (hD : D ⊆ internalBonds T) (hJ : 0 ≤ J)
    (Λ : Finset Site) :
    Separates (start Λ) (stop Λ) (fun f => J f.val) (fun f => erase J D f.val)
      (region Λ S) (region Λ T)ᶜ (region Λ T) := by
  refine ⟨fun _ hx => Finset.mem_compl.mpr (Finset.disjoint_left.mp (region_disjoint hd) hx),
    disjoint_compl_left, fun _ => erase_nonneg hJ D _, fun _ => erase_le hJ D _,
    fun _ _ => by simp, ?_⟩
  intro f hf
  apply ite_eq_right
  intro hm
  obtain ⟨hx, hy⟩ := mem_internal.mp (hD hm)
  rcases hf with h | h
  · exact Finset.mem_compl.mp h (mem_region.mpr hx)
  · exact Finset.mem_compl.mp h (mem_region.mpr hy)

theorem pin (hd : Disjoint S T) (hr : Angle.UniformCross Λ S T C)
    (hJ : 0 ≤ J) (hle : ∀ f, J f ≤ betaChi) :
    PinBound (field Λ J) (region Λ S) (region Λ T) (Real.exp (2 * C)) := by
  have hn : 0 ≤ fun f : ↥(internalBonds Λ) => J f.val := fun f => hJ f.val
  apply Angle.pinBound_of_cross hn (region_disjoint hd)
  intro t ht
  rw [Angle.pinField_region, Angle.pinField_region]
  exact (Angle.cross_mono (start Λ) (stop Λ) (J' := fun _ => betaChi) hn
    (fun _ => hle _) (Angle.supported_nonneg _ _ ht.le) (Angle.supported_nonneg _ _ ht.le)
    le_rfl le_rfl (Angle.supported_disjoint t (Finset.disjoint_left.mp hd))).trans (hr t ht)

def price (C : ℝ) := Real.exp (2 * (6 * C))

theorem price_pos (C : ℝ) : 0 < price C := Real.exp_pos _

theorem coupling_nonneg (K R : ℕ) (hb : 0 ≤ b) : 0 ≤ coupling K R b :=
  fun _ => ite_nonneg hb NonGaussian.Threshold.betaChi_pos.le

theorem coupling_le (K R : ℕ) (hb : b ≤ betaChi) (f : LatticeBond) :
    coupling K R b f ≤ betaChi := by
  unfold coupling
  split
  · exact hb
  · exact le_rfl

theorem cut_pin (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (Λ : Finset Site) (e : Bool) :
    PinBound (field Λ (erase (coupling K (radius B K n) b) (bonds B K n e)))
      (region Λ (side Λ B K n e)) (region Λ (boundary (depth B K n e))) (price C) :=
  pin (separated hg hr Λ e) (response hg hr hc Λ e) (erase_nonneg (coupling_nonneg _ _ hb) _)
    (fun f => (erase_le (coupling_nonneg _ _ hb) _ f).trans (coupling_le _ _ hb' f))


theorem on_cut (hg : Geometry p B K n) (hr : Ready B K n) (b : ℝ) (e : Bool) :
    ∀ f ∈ bonds B K n e, coupling K (radius B K n) b f = betaChi := by
  intro f hf
  have hd := separated hg hr (annulus B K n) e
  apply ite_eq_right
  intro hm
  exact Finset.disjoint_left.mp hd (contains (Finset.Subset.refl _) e
    (band_annulus hg (mem_internal.mp hm).1)) (mem_internal.mp (bonds_ends hg hr e hf)).1

theorem ordinary (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (ha : annulus B K n ⊆ Λ) (e : Bool)
    {F : SpinConfiguration 2 → ℝ} (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hd : DependsOn F (annulus B K n : Set Site)) :
    let J := coupling K (radius B K n) b
    mean Λ J F ≤ price C * mean Λ (erase J (bonds B K n e)) F := by
  intro J
  refine average_upper (separates (separated hg hr Λ e) (bonds_ends hg hr e)
    (coupling_nonneg _ _ hb) Λ) (price_pos C) (cut_pin hg hr hc hb hb' Λ e)
    (hf.comp (continuous_spin Λ)) (fun _ => hp _) ?_
  intro a z hz
  apply hd
  intro x hx
  have hu := hz ⟨x,ha hx⟩ (mem_region.mpr (contains ha e hx))
  simp only [spin, fillRegion, dite_eq_left (ha hx)]
  exact congrArg XY.point.symm hu

def clip (Λ : Finset Site) (σ : SpinConfiguration 2) : SpinConfiguration 2 :=
  fillRegion Λ XY.aligned (fun x => σ x.val)

theorem continuous_clip (Λ : Finset Site) : Continuous (clip Λ) :=
  (continuous_fill Λ XY.aligned).comp (continuous_pi fun _ => continuous_apply _)

theorem clip_spin (a : ↥Λ → Circle) : clip Λ (spin Λ a) = spin Λ a := by
  funext x
  by_cases hx : x ∈ Λ <;> simp only [clip, spin, fillRegion, hx, dite_true, dite_false]

theorem missing (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (ha : annulus B K n ⊆ Λ) (e : Bool)
    {F : SpinConfiguration 2 → ℝ} (hf : Continuous F) (hp : ∀ σ, 0 ≤ F σ)
    (hd : DependsOn F (remaining p e)) (j : Bool × Bool) :
    let J := coupling K (radius B K n) b
    mean Λ (erase J (bonds B K n e)) (fun σ => prediction J B K n j σ * F σ) ≤
      price C ^ 2 * mean Λ J (fun σ => prediction J B K n j σ * F σ) := by
  intro J
  have he : ∀ f ∈ internalBonds (side Λ B K n e), erase J (bonds B K n e) f = J f := by
    intro f hf
    apply ite_eq_right
    intro hm
    exact Finset.disjoint_left.mp (separated hg hr Λ e) (mem_internal.mp hf).1
      (mem_internal.mp (bonds_ends hg hr e hm)).1
  have hu : DependsOn (F ∘ clip Λ) ((side Λ B K n e \ annulus B K n : Finset Site) : Set Site) := by
    intro σ τ h
    apply hd
    intro x hx
    by_cases hm : x ∈ Λ
    · simp only [clip, fillRegion, dite_eq_left hm, h _ (remaining_subset hg e hx hm)]
    · simp only [clip, fillRegion, dite_eq_right hm]
  have h := compare (layout hg ha e) (annulus_nonempty hg) (side_subset _ _ _ _ _)
    (front hg _ _) (coupling_nonneg _ _ hb) he
    (separates (separated hg hr Λ e) (bonds_ends hg hr e) (coupling_nonneg _ _ hb) Λ)
    (price_pos C).le (cut_pin hg hr hc hb hb' Λ e) (hf.comp (continuous_clip Λ))
    (fun _ => hp _) hu j
  simpa only [mean, Function.comp_apply, clip_spin] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
