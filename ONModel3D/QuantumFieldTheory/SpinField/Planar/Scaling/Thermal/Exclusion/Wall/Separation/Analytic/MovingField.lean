module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Cavity

/-! On a separated compact set the convergence of the physical
stress entries is uniform over all lattice points of the set.
A moving choice of a bad point has a limit along the original
ultrafilter, and the displacement estimate removes the roundoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open Filter QFTInfra.Foundation
open scoped Topology
open Stress.Fixed renaming Observable → Probe
open Stress.Fixed.Gap.Report renaming Test → TestBound

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {m : ℕ}
    {X : ι → Fin m → Probe} {W : ι → Probe} {x y : ι → Fin m → Site}
    {r : ℝ} {a : Fin m → Point 2}

theorem unround (ht : Current.BoundedTwist) (hn : Tendsto N l atTop)
    (hw : ∀ i, TestBound (W i) 1) (hX : ∀ k, Walk.Priced l N (fun i => X i k))
    (hr : 0 < r) (hu : r ≤ 1) (hc : ∀ᶠ i in l, Walk.Clear (N i) r (W i) (x i))
    (hx : ∀ k, Tendsto (fun i => scale (N i) (x i k)) l (𝓝 (a k)))
    (hy : ∀ k, Tendsto (fun i => scale (N i) (y i k)) l (𝓝 (a k))) :
    Tendsto (fun i => value (W i) (y i) (X i) - value (W i) (x i) (X i)) l (𝓝 0) := by
  have hs : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < id b := self_mem_nhdsWithin
  have he := Walk.change ht hn hw hr hu hX
    (x := fun z : ℝ × ι => x z.2) (y := fun z => y z.2)
    (eventually_curry_iff.mpr (.of_forall fun _ => hc)) hs ha
    (eventually_curry_iff.mpr (ha.mono fun _ hb => eventually_all.mpr fun k =>
      near_box hn (hy k) (hx k) (by rwa [dist_self])))
  intro S hS
  have hh := (eventually_curry_iff.mp (he.eventually (show ∀ᶠ b in 𝓝 (0:ℝ), b ∈ S from hS)))
  exact hh.exists.choose_spec

theorem scale_add (n : ℕ) (b c : Site) : scale n (b+c) = scale n b + scale n c := by
  funext j
  simp [scale,add_div]

namespace Experiment

variable {Z : Experiment ι} {U : Ultrafilter ι} {s : Marks} {t : ℝ}
    {v : Point 2} {b : ι → Site} {A B C : ℝ} {p d : ℕ}

def gridField (Z : Experiment ι) (s : Marks) (t : ℝ) (j : Fin 3) (i : ι) (b : Site) :=
  value (Z.W i) (Fin.cons b (Z.centers s t i) : Fin (s.length+2+1) → Site) (Z.fresh s j i)

theorem Fits.moving_field (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t) (j : Fin 3)
    (hv : v ∈ Z.free s t)
    (hy : Tendsto (fun i => scale (Z.N i) (b i)) (U : Filter ι) (𝓝 v)) :
    Tendsto (fun i => Z.gridField s t j i (b i)) (U : Filter ι) (𝓝 (Z.field U s t j v)) := by
  obtain ⟨q,hq,hu,hc⟩ := h.inlet_clear hd hi ht hv
  have he := unround (x := Z.inlet s t v)
    (y := fun i => (Fin.cons (b i) (Z.centers s t i) : Fin (s.length+2+1) → Site))
    hb h.grows hw (h.fresh_price hA hB hC s j) hq hu hc (h.inlet_limit s t v)
    (fun k => by
      cases k using Fin.cases with
      | zero => exact hy
      | succ k =>
        simp only [Fin.cons_succ]
        exact h.placed _ _ _)
  simpa only [sub_add_cancel,zero_add] using!
    he.add (h.field_limit hb hw hA hB hC hd hi ht j hv)

theorem Fits.uniform_field (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t) (j : Fin 3)
    (k : Fin (s.length+2)) {K : Set (Point 2)} (hK : IsCompact K)
    (hf : ∀ y ∈ K, Z.site s t k + y ∈ Z.free s t) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in (U : Filter ι), ∀ b, scale (Z.N i) b ∈ K →
      |Z.gridField s t j i (Z.centers s t i k + b) -
        Z.field U s t j (Z.site s t k + scale (Z.N i) b)| < ε := by
  classical
  by_contra hn
  have hu := Ultrafilter.eventually_not.mpr hn
  push Not at hu
  obtain ⟨D,hD,hv⟩ := eventually_iff_exists_mem.mp hu
  choose! b h₁ h₂ using hv
  have hm : K ∈ U.map (fun i => scale (Z.N i) (b i)) :=
    Ultrafilter.mem_map.mpr (mem_of_superset hD (fun i hi => h₁ i hi))
  obtain ⟨y,hy,hl⟩ := hK.ultrafilter_le_nhds' _ hm
  have hs : Tendsto (fun i => scale (Z.N i) (b i)) (U : Filter ι) (𝓝 y) := hl
  have hg := h.moving_field (b := fun i => Z.centers s t i k + b i)
    hb hw hA hB hC hd hi ht j (hf _ hy)
    (by simpa only [scale_add] using (h.placed s t k).add hs)
  have hj := ((h.field_continuous hb hw hA hB hC hd hi ht j).continuousAt
    ((Z.open_free s t).mem_nhds (hf _ hy))).tendsto.comp (hs.const_add _)
  obtain ⟨i,ha,hb'⟩ := ((eventually_mem_set.mpr hD).and ((hg.dist hj).eventually_lt_const
    (show dist (Z.field U s t j (Z.site s t k + y)) _ < ε by simpa using he))).exists
  rw [Real.dist_eq] at hb'
  exact (h₂ i ha).not_gt hb'

end Experiment
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
