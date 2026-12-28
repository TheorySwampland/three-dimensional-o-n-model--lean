module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Permute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Magnetic.Mirror.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Normal

/-!
# Signed mirrors and moving source words

The doubled height is rounded by the same stencil as the points.
It may be positive, zero, or negative. Reflection of a slot need
not be available as a label of the given joint kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
namespace Tower.Charge.Magnetic.Mirror

open scoped RealInnerProductSpace

variable {ι : Type} {ρ : ℝ} {σ : Fin 2 → ι} {τ : Fin 3 × Fin 3 → ι}
    {H : PointSource.Collection ι}

open QFTInfra.LatticeMaximalCorrelation (axisReflection Normal IsLocalL2)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {Y : ι → PointSource n} {m k : ℕ} {d : ι → ℝ}

namespace Grid

def plane (ρ : ℝ) (j : ℕ) : ℤ :=
  Stencil.site (mesh j) (fun _ => 2 * ρ) 0

def sites (y : Config 2 m) (j : ℕ) := Stencil.site (mesh j) ∘ y

def sample (Y : ι → PointSource n) (l : Fin m → ι) (y : Config 2 m) (j : ℕ) : Observable :=
  Transfer.group (fun i => (Y (l i)).X j) (sites y (n j)) Finset.univ

theorem sample_apply (Y : ι → PointSource n) (l : Fin m → ι)
    (y : Config 2 m) (j : ℕ) (ξ : SpinConfiguration 2) :
    sample Y l y j ξ = ∏ i, (Y (l i)).X j (QFTInfra.LatticeMaximalCorrelation.translate (sites y (n j) i) ξ) := rfl

theorem sample_bounded (Y : ι → PointSource n) (l : Fin m → ι)
    (y : Config 2 m) (j : ℕ) : IsBoundedObservable (sample Y l y j) :=
  Transfer.group_bounded (fun i => (Y (l i)).bounded j) _ _

theorem plane_limit (hn : Tendsto n atTop atTop) (ρ : ℝ) :
    Tendsto (fun j => (mesh (n j)).val * (plane ρ (n j) : ℝ)) atTop (𝓝 (2 * ρ)) :=
  tendsto_pi_nhds.mp
    (Stencil.tendsto_site (mesh_vanishing.comp hn)
      (tendsto_const_nhds (x := fun _ : Fin 3 => 2 * ρ))) 0

theorem sites_limit (hn : Tendsto n atTop atTop) (y : Config 2 m) :
    Tendsto (fun j => position (mesh (n j)) ∘ sites y (n j)) atTop (𝓝 y) :=
  Compact.representatives (mesh_vanishing.comp hn) y

theorem mirrored_limit (hn : Tendsto n atTop atTop) (ρ : ℝ) (y : Config 2 m) :
    Tendsto (fun j => position (mesh (n j)) ∘
      (axisReflection 0 (plane ρ (n j)) ∘ sites y (n j))) atTop
      (𝓝 (reflect ρ ∘ y)) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun a => ?_
  have hi := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (sites_limit hn y) i) a
  by_cases ha : a = 0
  · subst a
    simpa only [Function.comp_apply, reflect_zero, position, axisReflection, Function.update_self,
      Int.cast_sub, mul_sub] using (plane_limit hn ρ).sub hi
  simpa only [Function.comp_apply, reflect, Function.update_of_ne ha, position, axisReflection] using hi

theorem mirror_add (t : ℤ) (x v : Site) :
    axisReflection 0 t x + axisReflection 0 0 v = axisReflection 0 t (x+v) := by
  funext i
  by_cases hi : i = 0
  · subst i
    simp [axisReflection]
    ring
  simp [axisReflection,hi]

theorem translated (t : ℤ) (x : Site) (ξ : SpinConfiguration 2) :
    QFTInfra.LatticeMaximalCorrelation.translate (axisReflection 0 t x) ξ ∘ axisReflection 0 0 =
      QFTInfra.LatticeMaximalCorrelation.translate x (ξ ∘ axisReflection 0 t) := by
  funext i
  simp only [Function.comp_apply, QFTInfra.LatticeMaximalCorrelation.translate, mirror_add]

theorem joint (hj : PointSource.Joint ν Y H)
    (l : Fin m → ι) (a : Fin k → ι) {x : Config 2 m} {y : Config 2 k}
    (hi : Function.Injective (Fin.append x y))
    {s : ℕ → Fin m → Site} {t : ℕ → Fin k → Site}
    (hs : Tendsto (fun j => position (mesh (n j)) ∘ s j) atTop (𝓝 x))
    (ht : Tendsto (fun j => position (mesh (n j)) ∘ t j) atTop (𝓝 y)) :
    Tendsto (fun j => pairing ν (Transfer.group (fun i => (Y (l i)).X j) (s j) Finset.univ)
      (Transfer.group (fun i => (Y (a i)).X j) (t j) Finset.univ))
      atTop (𝓝 (H (m+k) (Fin.append l a) (Fin.append x y))) := by
  have hp : Tendsto (fun j => position (mesh (n j)) ∘ Fin.append (s j) (t j))
      atTop (𝓝 (Fin.append x y)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i =>
      simpa only [Function.comp_apply, Fin.append_left] using tendsto_pi_nhds.mp hs i
    | right i =>
      simpa only [Function.comp_apply, Fin.append_right] using tendsto_pi_nhds.mp ht i
  refine (hj.tendsto (Fin.append l a) (x := fun j => Fin.append (s j) (t j)) hi hp).congr
    fun j => ?_
  simp only [PointSource.reading, Transfer.productWord, Fin.prod_univ_add, Fin.append_left,
    Fin.append_right, pairing, Transfer.group]

def flipped (V : PointSource n) : PointSource n where
  X j ξ := V.X j (ξ ∘ (Normal.axis 0).mirror 0)
  r := V.r
  bounded j := (V.bounded j).reindex _
  support j := by
    intro ξ η he
    refine V.support j fun x hx => he _ ?_
    have hi := ((Normal.axis 0).mirror_isometry 0).dist_eq x 0
    rw [show (Normal.axis 0).mirror 0 0 = 0 by simp, dist_zero_right, dist_zero_right] at hi
    exact mem_box_norm.mpr (hi.le.trans (mem_box_norm.mp hx))
  shrinks := V.shrinks

theorem degree_flipped {V : PointSource n} {p : ℝ}
    (h : V.Degree p) : (flipped V).Degree p := by
  obtain ⟨C,hC,hb⟩ := h
  refine ⟨C,hC,?_⟩
  simpa only [flipped, prediction_mirror] using hb

theorem mixed_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ι → PointSource n) (w : Word ι ρ) (j : ℕ) :
    Sphere.mirrorSquare ν (plane ρ (n j)) (sample Y w.label w.point j) =
      PointSource.reading ν (Fin.append (Y ∘ w.label) (flipped ∘ Y ∘ w.label)) id j
        (Fin.append (sites w.point (n j))
          (axisReflection 0 (plane ρ (n j)) ∘ sites w.point (n j))) := by
  simp only [PointSource.reading, Transfer.productWord, id_eq, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Function.comp_apply, flipped, Normal.axis_mirror,
    translated, Sphere.mirrorSquare, sample_apply]

theorem bounded_square (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, (Y i).Degree (d i)) (w : Word ι ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
      Sphere.mirrorSquare ν (plane ρ (n j)) (sample Y w.label w.point j) ≤ C := by
  let V := Fin.append (Y ∘ w.label) (flipped ∘ Y ∘ w.label)
  let p := Fin.append (d ∘ w.label) (d ∘ w.label)
  have hv : ∀ i, (V i).Degree (p i) := by
    intro i
    cases i using Fin.addCases with
    | left i => simpa only [V,p,Fin.append_left,Function.comp_apply] using hd (w.label i)
    | right i => simpa only [V,p,Fin.append_right,Function.comp_apply] using degree_flipped (hd (w.label i))
  let y := Fin.append w.point (reflect ρ ∘ w.point)
  have hy : Function.Injective y := by
    refine Fin.append_injective_iff.mpr ⟨w.distinct,
      (reflect_involutive ρ).injective.comp w.distinct, ?_⟩
    intro i k h
    have he := congrFun h 0
    rw [Function.comp_apply, reflect_zero] at he
    linarith only [he,w.below i,w.below k]
  let s (j : ℕ) := Fin.append (sites w.point (n j))
    (axisReflection 0 (plane ρ (n j)) ∘ sites w.point (n j))
  have hs : Tendsto (fun j => position (mesh (n j)) ∘ s j) atTop (𝓝 y) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    cases i using Fin.addCases with
    | left i =>
      simpa only [s,y,Function.comp_apply,Fin.append_left] using
        tendsto_pi_nhds.mp (sites_limit hn w.point) i
    | right i =>
      simpa only [s,y,Function.comp_apply,Fin.append_right] using
        tendsto_pi_nhds.mp (mirrored_limit hn ρ w.point) i
  obtain ⟨L,hL,hm,hu⟩ := exists_compact_subset (isOpen_injective_config _) hy
  obtain ⟨C,hC,hb⟩ := (PointSource.reading_charts hν ht hn hv id).locallyBounded
    (mesh_vanishing.comp hn) [] L hL (fun _ hh => hu hh)
  refine ⟨C + 1, by positivity, ?_⟩
  filter_upwards [hb, hs.eventually (mem_interior_iff_mem_nhds.mp hm)] with j hj hj'
  rw [mixed_square]
  exact (le_abs_self _).trans ((hj (s j) hj').trans (lt_add_one _).le)

end Grid

end Tower.Charge.Magnetic.Mirror
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
