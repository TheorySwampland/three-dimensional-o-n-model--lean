module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Extend.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Sphere.Cauchy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Flux.Price
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis

/-! # Exterior words and their reflected squares at the third-axis mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

variable {ι : Type} {n : ℕ → ℕ} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {τ : Fin 3 × Fin 3 → ι}
    {i j : ι} {v : Tier.Ward.Velocity} {t h : ℝ} {m : ℕ} {y : Config 2 m}

namespace Extend

open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.LatticeMaximalCorrelation (translate Normal)

variable {x : ℕ → Fin m → Site}

def sample (Y : ι → PointSource n) (l : Fin m → ι) (x : Fin m → Site) (k : ℕ) :
    Observable :=
  Transfer.group (fun a => (Y (l a)).X k) x Finset.univ

theorem sample_bounded (Y : ι → PointSource n) (l : Fin m → ι) (x : Fin m → Site) (k : ℕ) :
    IsBoundedObservable (sample Y l x k) :=
  Transfer.group_bounded (fun a => (Y (l a)).bounded k) x _

def across (h : ℝ) (z : Point 2) : Point 2 := Function.update z 2 (2*h - z 2)

@[simp] theorem across_two (h : ℝ) (z : Point 2) : across h z 2 = 2*h - z 2 :=
  Function.update_self ..

theorem across_involutive (h : ℝ) : Function.Involutive (across h) := by
  intro z
  funext a
  by_cases ha : a = 2
  · rw [ha,across_two,across_two,sub_sub_cancel]
  simp [across,ha]

theorem across_limit (hn : Tendsto n atTop atTop) (hh : 0 < h)
    (hx : Tendsto (fun k => position (mesh (n k)) ∘ x k) atTop (𝓝 y)) :
    Tendsto (fun k => position (mesh (n k)) ∘
      (axisReflection 2 (2 * ⌊h * n k⌋₊) ∘ x k)) atTop (𝓝 (across h ∘ y)) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  have ha := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx a) b
  by_cases hb : b = 2
  · subst b
    simpa only [Function.comp_apply, across_two, position, axisReflection, Function.update_self,
      Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, mul_sub, mul_left_comm] using
        ((PointSource.fraction_limit hn hh).const_mul 2).sub ha
  simpa only [Function.comp_apply, across, Function.update_of_ne hb, position, axisReflection] using ha

private theorem translate_reflect (s : ℕ) (u : Site) (σ : SpinConfiguration 2) :
    QFTInfra.LatticeMaximalCorrelation.translate (axisReflection 2 (2*s) u) σ ∘ axisReflection 2 0 =
      QFTInfra.LatticeMaximalCorrelation.translate u (σ ∘ axisReflection 2 (2*s)) := by
  funext z
  apply congrArg σ
  funext a
  by_cases ha : a = 2
  · subst a
    simp [axisReflection]
    ring
  simp [axisReflection,ha]

theorem sample_square (ν : ProbabilityMeasure (SpinConfiguration 2))
    (Y : ι → PointSource n) (l : Fin m → ι) (s k : ℕ) (u : Fin m → Site) :
    form ν s (sample Y l u k) (sample Y l u k) =
      PointSource.reading ν (Fin.append (Y ∘ l) (reflected ∘ Y ∘ l)) id k
        (Fin.append u (axisReflection 2 (2*s) ∘ u)) := by
  simp only [PointSource.reading, Transfer.productWord, id_eq, Fin.prod_univ_add,
    Fin.append_left, Fin.append_right, Function.comp_apply, reflected, flip,
    translate_reflect, form, sample, Transfer.group]

/-- No reflected label is required in the extraction. A local chart bounds
the word formed from the original sources and reflected copies. -/
theorem bounded_square (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ i, ∃ p, (Y i).Degree p)
    (hh : 0 < h) (l : Fin m → ι)
    (hx : Tendsto (fun k => position (mesh (n k)) ∘ x k) atTop (𝓝 y))
    (hy : Function.Injective y) (hs : ∀ a, 2*h < y a 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      form ν ⌊h * n k⌋₊ (sample Y l (x k) k) (sample Y l (x k) k) ≤ C := by
  choose d hp using hd
  let V := Fin.append (Y ∘ l) (reflected ∘ Y ∘ l)
  let p := Fin.append (d ∘ l) (d ∘ l)
  have hv : ∀ a, (V a).Degree (p a) := by
    intro a
    cases a using Fin.addCases with
    | left a => simpa only [V,p,Fin.append_left,Function.comp_apply] using hp (l a)
    | right a =>
      simpa only [V,p,Fin.append_right,Function.comp_apply] using reflected_degree (hp (l a))
  let z := Fin.append y (across h ∘ y)
  have hz : Function.Injective z := by
    refine Fin.append_injective_iff.mpr ⟨hy,(across_involutive h).injective.comp hy,?_⟩
    intro a b he
    have hl := congrFun he 2
    rw [Function.comp_apply,across_two] at hl
    linarith only [hl,hs a,hs b,hh]
  let s (k : ℕ) := Fin.append (x k) (axisReflection 2 (2 * ⌊h * n k⌋₊) ∘ x k)
  have hl : Tendsto (fun k => position (mesh (n k)) ∘ s k) atTop (𝓝 z) := by
    refine tendsto_pi_nhds.mpr fun a => ?_
    cases a using Fin.addCases with
    | left a =>
      simpa only [s,z,Function.comp_apply,Fin.append_left] using tendsto_pi_nhds.mp hx a
    | right a =>
      simpa only [s,z,Function.comp_apply,Fin.append_right] using
        tendsto_pi_nhds.mp (across_limit hn hh hx) a
  obtain ⟨L,hL,hm,hu⟩ := exists_compact_subset (isOpen_injective_config _) hz
  obtain ⟨C,hC,hb⟩ := (PointSource.reading_charts hν ht hn hv id).locallyBounded
    (mesh_vanishing.comp hn) [] L hL (fun _ h => hu h)
  refine ⟨C+1, by positivity, ?_⟩
  filter_upwards [hb,hl.eventually (mem_interior_iff_mem_nhds.mp hm)] with k hk hmem
  rw [sample_square]
  exact (le_abs_self _).trans ((hk (s k) hmem).trans (lt_add_one _).le)

theorem above (hn : Tendsto n atTop atTop) (hh : 0 < h)
    (hx : Tendsto (fun k => position (mesh (n k)) ∘ x k) atTop (𝓝 y))
    (hs : ∀ a, 2*h < y a 2) :
    ∀ᶠ k in atTop, Transfer.support (x k) Finset.univ ⌊h * n k⌋₊ ⊆
      {z | 2 * (⌊h*n k⌋₊ : ℤ) ≤ (Normal.axis 2).ht z} := by
  have ha : ∀ᶠ k in atTop, ∀ a, 2 * (⌊h*n k⌋₊ : ℤ) ≤ x k a 2 := by
    refine eventually_all.mpr fun a => ?_
    have hl := ((PointSource.fraction_limit hn hh).const_mul 2).eventually_lt
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hx a) 2) (hs a)
    filter_upwards [hl] with k hk
    change 2 * ((mesh (n k)).val * (⌊h * n k⌋₊:ℝ)) <
      (mesh (n k)).val * (x k a 2 : ℝ) at hk
    rw [mul_left_comm] at hk
    exact_mod_cast ((mul_lt_mul_iff_right₀ (mesh (n k)).property).mp hk).le
  filter_upwards [ha] with k hk z hz
  obtain ⟨a,_,u,hu,rfl⟩ := Set.mem_iUnion₂.mp hz
  have hb : -(⌊h * n k⌋₊:ℤ) ≤ u 2 :=
    (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu 2)).1
  change 2 * (⌊h * n k⌋₊:ℤ) ≤ (Normal.axis 2).ht (x k a + u)
  rw [Normal.axis_ht, Pi.add_apply]
  have := hk a
  omega

/-! A side of the plane and the opposite reflected word. -/

open Construction.Displacement (inBox_bounded)

theorem difference_support (ht : 0 < t) (hh : 16*t ≤ h) :
    ∀ᶠ k in atTop, DependsOn
      ((Y j).X k - Flux.F Y i τ (weight v.field Visitor.cutoff) v.degree t k)
      (box ⌊h * n k⌋₊ : Set Site) := by
  have hp : 0 < h := by linarith
  have hs : 0 < t / 128 := by positivity
  filter_upwards [(Y j).support_fraction hp,(Y i).support_fraction hs,
    eventually_all.mpr (fun a => (Y (τ a)).support_fraction hs)] with k hj hi hu
  have hb : Flux.outer n t k ≤ ⌊h * n k⌋₊ := by
    apply Nat.le_floor
    unfold Flux.outer
    push_cast
    exact (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0 ≤ t * (n k:ℝ)))
      (by norm_num : (0:ℝ) ≤ 16)).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _))
  intro σ ξ hσ
  exact congrArg₂ (· - ·) (dependsOn_box_mono hj ((Y j).support k) hσ)
    (dependsOn_box_mono hb (Flux.support ht hi hu) hσ)

theorem cauchy (hν : IsFreeBoundaryState betaChi ν)
    (l : Fin m → ι) (x : Fin m → Site) (k s : ℕ) {X : Observable}
    (hX : IsBoundedObservable X) (hx : DependsOn X (box s : Set Site))
    (hy : ∀ a, (Y (l a)).r k ≤ s)
    (ha : Transfer.support x Finset.univ s ⊆ {z | 2 * (s:ℤ) ≤ (Normal.axis 2).ht z})
    {C : ℝ} (hb : form ν s (sample Y l x k) (sample Y l x k) ≤ C) :
    pairing ν X (sample Y l x k) ^ 2 ≤ form ν s X X * C := by
  have hlo : (box s : Set Site) ⊆ {z | (Normal.axis 2).ht z ≤ 2*(s:ℤ)} := by
    intro z hz
    have h : z 2 ≤ (s:ℤ) := (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hz 2)).2
    change (Normal.axis 2).ht z ≤ 2*(s:ℤ)
    rw [Normal.axis_ht]
    omega
  have hg := Transfer.group_local ν (fun a => (Y (l a)).bounded k)
    (fun a => dependsOn_box_mono (hy a) ((Y (l a)).support k)) x Finset.univ
  have he := Dipole.Reflection.scalar_sq_le (Threshold.reflected hν).1 (Normal.axis 2)
    (le_refl (2*(s:ℤ))) (box s).finite_toSet hlo (Transfer.finite_support ..) ha
    (inBox_bounded ν hX hx) hg
  rw [Normal.axis_mirror] at he
  have hp : 0 ≤ form ν s X X := (form_sq hν hX hx le_rfl).symm ▸ sq_nonneg _
  exact he.trans (mul_le_mul_of_nonneg_left hb hp)

theorem limit_zero (hν : IsFreeBoundaryState betaChi ν) (ht : Current.BoundedTwist)
    (hn : Tendsto n atTop atTop) (hd : ∀ a, ∃ p, (Y a).Degree p)
    (hh : 0 < h) (l : Fin m → ι)
    {x : ℕ → Fin m → Site}
    (hx : Tendsto (fun k => position (mesh (n k)) ∘ x k) atTop (𝓝 y))
    (hy : Function.Injective y) (hs : ∀ a, 2*h < y a 2)
    {X : ℕ → Observable} (hX : ∀ k, IsBoundedObservable (X k))
    (hu : ∀ᶠ k in atTop, DependsOn (X k) (box ⌊h * n k⌋₊ : Set Site))
    (hm : Tendsto (fun k => form ν ⌊h*n k⌋₊ (X k) (X k)) atTop (𝓝 0))
    {D : ℝ} (hl : Tendsto (fun k => pairing ν (X k) (sample Y l (x k) k)) atTop (𝓝 D)) :
    D = 0 := by
  obtain ⟨C,_,hc⟩ := bounded_square hν ht hn hd hh l hx hy hs
  have hf : D ^ 2 ≤ 0 * C := by
    refine le_of_tendsto_of_tendsto (hl.pow 2) (hm.mul_const C) ?_
    filter_upwards [hu,above hn hh hx hs,hc,
      eventually_all.mpr (fun a => (Y (l a)).support_fraction hh)] with k hu' ha hb hr
    exact cauchy hν l (x k) k _ (hX k) hu' hr ha hb
  rw [zero_mul] at hf
  exact sq_eq_zero_iff.mp (le_antisymm hf (sq_nonneg _))

end Extend

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
