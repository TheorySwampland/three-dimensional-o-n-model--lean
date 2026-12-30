module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Close.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Compare the digit states on an arbitrary patch of the finite
plane. Use its collar both to separate the rest of the plane and to
separate a change of field in the ambient lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Filter Finset StatisticalMechanics
open Equator.Loop.Time.Light
open Equator.Plane (layer data block block_mono place)
open Equator.Prior (cmi)
open Equator.Prior.Square (flat_box)
open Equator.Prior.Volume (flat_time)
open Turn (tilted ensemble)
open Sphere.Probe.Box (pair)
open Amplitude (Mirror)

local notation "PatchSite" => UniqueCFT.Entropy.Sweep.Site

def Guard (a : Spacing) (n : ℕ) (R b L H δ : ℝ) : Prop :=
  ∀ {f : ↥(box n) → ℝ} {A : Finset PatchSite} {Z : Finset PatchSite} {Y : Finset Site},
    0 ≤ f → A ⊆ layer n → Z ⊆ layer n →
    (∀ i ∈ A, a.val * ‖place i‖ ≤ R + 1) →
    (∀ i ∈ A, ∀ u : ↥(box n), a.val * dist u.val (place i) ≤ 2*b →
      L ≤ f u ∧ f u ≤ H) →
    (∀ i ∈ A, ∀ y ∈ Y, b ≤ a.val * dist (place i) y) →
    cmi (ensemble (tilted f)) (Equator.Prior.flat Z) (Equator.Prior.flat A) Y ≤ δ

def tube (a : Spacing) (b : ℝ) (A : Finset PatchSite) (x : Site) : Prop :=
  ∃ i ∈ A, a.val * dist x (place i) ≤ b

def error (N : ℕ) (t K : ℝ) := 2 * t * (1 + N * price K)

variable {n N : ℕ} {a : Spacing} {R b L H t K : ℝ} {A : Finset PatchSite}
    {f g : Mirror n} {u : ↥(box n) → ℝ}

theorem collar (h : Guard a n R b L H (t^2)) (hN : 0 < N) (ht : 0 < t) (ht' : t ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (ha : A ⊆ layer n) (hr : ∀ i ∈ A, a.val * ‖place i‖ ≤ R)
    (hf : 0 ≤ f.field) (hg : 0 ≤ g.field)
    (hu : f.field ≤ (N:ℝ) • u) (hv : g.field ≤ (N:ℝ) • u) (hk : pair 0 u u ≤ K)
    (he : ∀ x : ↥(box n), tube a (4*b) A x.val →
      f.field x = g.field x ∧ L ≤ f.field x ∧ f.field x ≤ H) :
    ∀ᶠ k in atTop, Read.Align.Close (Strong.Region (block_mono (le_refl k) ha))
      (Wave.full (data (ensemble f.law)) (block k (layer n)))
      (Wave.full (data (ensemble g.law)) (block k (layer n))) (6 * √(error N t K)) := by
  classical
  let C := (layer n).filter fun i => tube a b A (place i)
  let Z := C \ A
  let B := layer n \ C
  let D := (box n).filter fun x => ¬ tube a (4*b) A x
  have hac : A ⊆ C := fun i hi =>
    mem_filter.mpr ⟨ha hi,i,hi,by rw [dist_self,mul_zero]; exact hb.le⟩
  have hcl : C ⊆ layer n := filter_subset _ _
  have hzl : Z ⊆ layer n := sdiff_subset.trans hcl
  have hza : Z ∪ A = C := sdiff_union_of_subset hac
  have hcb : Disjoint C B := disjoint_sdiff_self_right
  have hxy : Disjoint (Z ∪ A) B := hza ▸ hcb
  have hall : Z ∪ A ∪ B = layer n := hza ▸ union_sdiff_of_subset hcl
  have hfar (i) (hi : i ∈ A) (y) (hy : y ∈ Equator.Prior.flat B) : b ≤ a.val * dist (place i) y := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [dist_comm]
    exact le_of_not_ge fun h' => (mem_sdiff.mp hj).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hj).1,i,hi,h'⟩)
  have hR (i) (hi : i ∈ A) := (hr i hi).trans (le_add_of_nonneg_right zero_le_one)
  have hnear (i) (hi : i ∈ A) (x : ↥(box n)) (hx : a.val * dist x.val (place i) ≤ 2*b) :=
    he x ⟨i,hi,by linarith only [hx,hb]⟩
  have h₁ := h hf ha hzl hR (fun i hi x hx => (hnear i hi x hx).2) hfar
  have h₂ := h hg ha hzl hR (fun i hi x hx =>
    (hnear i hi x hx).1 ▸ (hnear i hi x hx).2) hfar
  have hK : 0 < price K := zero_lt_one.trans (price_one _)
  have ht₁ : t^2 < error N t K := by
    have hn : 0 ≤ (N:ℝ) * price K := by positivity
    rw [error]
    nlinarith only [ht,ht',hn]
  refine angles f g disjoint_sdiff_self_left hxy hall ha (h₁.trans_lt ht₁)
    (h₂.trans_lt ht₁) ?_
  rw [hza]
  have hc (i) (hi : i ∈ C) := (mem_filter.mp hi).2
  have hc' (i) (hi : i ∈ C) (x : Site) (hx : a.val * dist x (place i) ≤ 2*b) :
      tube a (4*b) A x := by
    obtain ⟨j,hj,hij⟩ := hc i hi
    refine ⟨j,hj,?_⟩
    have hd := mul_le_mul_of_nonneg_left (dist_triangle x (place i) (place j)) a.property.le
    linarith only [hd,hx,hij,hb]
  have hcd (i) (hi : i ∈ C) (x) (hx : x ∈ D) : b ≤ a.val * dist (place i) x := by
    rw [dist_comm]
    exact le_of_not_ge fun h' => (mem_filter.mp hx).2 (hc' i hi x (by linarith only [h',hb]))
  have hd : Disjoint (Equator.Prior.flat C) D := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hh := hcd i hi _ hx'
    rw [dist_self,mul_zero] at hh
    exact hb.not_ge hh
  have hd' (x : ↥(box n)) (hx : x.val ∉ D) : tube a (4*b) A x.val :=
    Classical.byContradiction fun hn => hx (mem_filter.mpr ⟨x.property,hn⟩)
  refine (two_lines hN ht hd hf hg hu hv hk (fun x hx => (he x (hd' x hx)).1) ?_).trans ?_
  swap
  · rw [error]
    linarith only [ht]
  intro v hv he'
  have hR' (i) (hi : i ∈ C) : a.val * ‖place i‖ ≤ R + 1 := by
    obtain ⟨j,hj,hij⟩ := hc i hi
    have h' := norm_sub_norm_le (place i) (place j)
    rw [← dist_eq_norm] at h'
    linarith only [mul_le_mul_of_nonneg_left h' a.property.le,hij,hr j hj,hb']
  have hne (i) (hi : i ∈ C) (x : ↥(box n)) (hx : a.val * dist x.val (place i) ≤ 2*b) :
      L ≤ v x ∧ v x ≤ H := by
    have Hx := hc' i hi _ hx
    rw [he' x (fun hm => (mem_filter.mp hm).2 Hx)]
    exact (he x Hx).2
  simpa only [Equator.Prior.flat,image_empty] using h hv hcl (empty_subset _) hR' hne hcd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
