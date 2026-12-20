module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PointGram

/-! Point words in the common labelled Hilbert space. Two independent
approximants have the same Gram limit, so the vectors exist in norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open scoped Topology InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinateFieldMirror coordinatePacketTransverse coordinatePacketTransverse_at_normal
    IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest unitBumpTest_add
    translateTest translateTest_apply shiftProbe shiftProbe_apply)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N}
  {i : Fin 3} {k l : ℕ} {x : Config 2 k} {y : Config 2 l}

/-- The same positive radius is used in every coordinate. -/
def radius (m : ℕ) : ℝ := 1 / ((m:ℝ)+1)

theorem radius_pos (m : ℕ) : 0 < radius m := by unfold radius; positivity

theorem radius_tendsto : Tendsto radius atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def probes (x : Config 2 k) (m : ℕ) (j : Fin k) : RealTest :=
  unitBumpTest (x j) (radius m) (radius_pos m)

theorem probes_bump (x : Config 2 k) (m : ℕ) (j : Fin k) :
    IsUnitBumpAt (probes x m j) (x j) (radius m) :=
  isUnitBumpAt_unitBumpTest _ _ _

theorem Positive.probes_support (hx : Positive i x) :
    ∀ᶠ m in atTop, tsupport ⇑(productTest (probes x m)) ⊆ half (coordinateFieldMirror i) k :=
  hx.eventually_support radius_tendsto (Eventually.of_forall (probes_bump x))

variable (h : Reflected M (coordinateFieldMirror i))

def point (a : Fin k → Fin N) (x : Config 2 k) : h.gram.Space :=
  limUnder atTop (fun m => smearing h a (probes x m))

theorem ChartDensity.point_limit (hd : ChartDensity M K) (a : Fin k → Fin N)
    (hx : Positive i x) :
    Tendsto (fun m => smearing h a (probes x m)) atTop (𝓝 (point h a x)) := by
  have ht := hd.gram_limit h a a hx hx
    (u := (atTop : Filter ℕ) ×ˢ atTop)
    (F := fun p : ℕ × ℕ => probes x p.1) (G := fun p => probes x p.2)
    (radius_tendsto.comp tendsto_fst) (radius_tendsto.comp tendsto_snd)
    (Eventually.of_forall fun p => probes_bump x p.1)
    (Eventually.of_forall fun p => probes_bump x p.2)
  obtain ⟨v,hv,_⟩ := NonzeroQFT.exists_tendsto_of_tendsto_gram
    (v := fun m => smearing h a (probes x m)) ht
  exact tendsto_nhds_limUnder ⟨v,hv⟩

theorem ChartDensity.point_gram (hd : ChartDensity M K) (a : Fin k → Fin N) (b : Fin l → Fin N)
    (hx : Positive i x) (hy : Positive i y) :
    ⟪point h a x,point h b y⟫_ℂ = (K (k+l) (Fin.append a b) (mirrorPair i x y) : ℂ) := by
  have ht := hd.gram_limit h a b hx hy (F := probes x) (G := probes y)
    radius_tendsto radius_tendsto (Eventually.of_forall (probes_bump x))
    (Eventually.of_forall (probes_bump y))
  exact tendsto_nhds_unique ((hd.point_limit h a hx).inner (hd.point_limit h b hy)) ht

/-- Convergence does not depend on the details of the positive probes. -/
theorem ChartDensity.point_limit_of_bumps (hd : ChartDensity M K) (a : Fin k → Fin N)
    (hx : Positive i x) {F : ℕ → Fin k → RealTest} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 0))
    (hf : ∀ᶠ m in atTop, ∀ j, IsUnitBumpAt (F m j) (x j) (r m)) :
    Tendsto (fun m => smearing h a (F m)) atTop (𝓝 (point h a x)) := by
  let u (m : ℕ) := smearing h a (F m)
  let v (m : ℕ) := smearing h a (probes x m)
  have hxy := hd.gram_limit h a a hx hx (F := F) (G := probes x) hr radius_tendsto
    hf (Eventually.of_forall (probes_bump x))
  have hxx := hd.gram_limit h a a hx hx (F := F) (G := F) hr hr hf hf
  have hyy := hd.gram_limit h a a hx hx (F := probes x) (G := probes x)
    radius_tendsto radius_tendsto (Eventually.of_forall (probes_bump x))
    (Eventually.of_forall (probes_bump x))
  have hh : Tendsto (fun m => ‖u m - v m‖^2) atTop (𝓝 0) := by
    simp_rw [norm_sub_sq (𝕜 := ℂ),← inner_self_eq_norm_sq (𝕜 := ℂ)]
    have he := ((Complex.continuous_re.continuousAt.tendsto.comp hxx).sub
      ((Complex.continuous_re.continuousAt.tendsto.comp hxy).const_mul 2)).add
        (Complex.continuous_re.continuousAt.tendsto.comp hyy)
    rw [show ∀ z : ℝ, z - 2*z + z = 0 by intro z; ring] at he
    exact he
  have hs : Tendsto (fun m => ‖u m - v m‖) atTop (𝓝 0) := by
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hh.sqrt
  have hu : Tendsto (fun m => u m - v m) atTop (𝓝 0) :=
    squeeze_zero_norm (fun _ => le_rfl) hs
  have huv := hu.add (hd.point_limit h a hx)
  simpa only [u,v,sub_add_cancel,zero_add] using huv

theorem Positive.shift (hx : Positive i x) {w : Point 2} (hw : 0 ≤ w i) :
    Positive i (fun a => x a + w) :=
  ⟨fun j => add_pos_of_pos_of_nonneg (hx.1 j) hw, fun _ _ h => hx.2 (add_right_cancel h)⟩

theorem shift_productTest (f : Fin k → RealTest) (w : Point 2) :
    translateTest (-w) (productTest f) = productTest (fun j => shiftProbe w (f j)) := by
  ext z
  simp only [translateTest_apply,productTest_apply,shiftProbe_apply,sub_eq_add_neg]

theorem orbit_smearing (a : Fin k → Fin N) (t : ℝ) (y : Plane)
    {f g : Fin k → RealTest}
    (hf : tsupport ⇑(productTest f) ⊆ half (coordinateFieldMirror i) k)
    (hg : tsupport ⇑(productTest g) ⊆ half (coordinateFieldMirror i) k)
    (he : translateTest (-(orbitOffset i t y).val) (productTest f) = productTest g) :
    orbit h t y (smearing h a f) = smearing h a g := by
  rw [smearing_of_support h a hf,smearing_of_support h a hg,orbit,h.translate_vector]
  have heq (F G : Test 2 k) (hF : tsupport ⇑F ⊆ half (coordinateFieldMirror i) k)
      (hG : tsupport ⇑G ⊆ half (coordinateFieldMirror i) k) (ht : F = G) :
      h.gram.vector ⟨k,a,F,hF⟩ = h.gram.vector ⟨k,a,G,hG⟩ := by cases ht; rfl
  exact heq _ _ _ _ he

theorem ChartDensity.point_translate (hd : ChartDensity M K) (a : Fin k → Fin N)
    (hx : Positive i x) (t : ℝ) (ht : 0 ≤ t) (y : Plane) :
    orbit h t y (point h a x) =
      point h a (fun j => x j + (t • axis i + coordinatePacketTransverse i y)) := by
  let w := t • axis i + coordinatePacketTransverse i y
  have hw : 0 ≤ w i := by simpa [w,axis,coordinatePacketTransverse_at_normal] using ht
  have hy := hx.shift hw
  apply tendsto_nhds_unique_of_eventuallyEq
    (((orbit h t y).continuous.tendsto _).comp (hd.point_limit h a hx))
    (hd.point_limit h a hy)
  filter_upwards [hx.probes_support,hy.probes_support] with m hf hg
  apply orbit_smearing h a t y hf hg
  rw [orbitOffset_val i ht,shift_productTest]
  apply congrArg productTest
  funext j
  exact (unitBumpTest_add (x j) w (radius m) (radius_pos m)).symm

theorem positive_nil (i : Fin 3) (x : Config 2 0) : Positive i x :=
  ⟨fun a => a.elim0,fun a => a.elim0⟩

theorem ChartDensity.nil {μ : FieldLaw N} (hd : ChartDensity M K) (hm : RepresentsMoments μ M)
    (a : Fin 0 → Fin N) (x : Config 2 0) : K 0 a x = 1 := by
  have ht := hd.product_limit a (show x ∈ chart 0 from ⟨0,(positive_nil 0 x).2⟩)
    (probes x) _ radius_tendsto (Eventually.of_forall (probes_bump x))
  have he (m : ℕ) : M 0 a (productTest (probes x m)) = 1 := by
    rw [hm.normalized,productTest_apply]
    simp
  simp_rw [he] at ht
  exact_mod_cast (tendsto_nhds_unique ht tendsto_const_nhds)

theorem ChartDensity.point_vacuum {μ : FieldLaw N} (hd : ChartDensity M K)
    (hm : RepresentsMoments μ M) :
    ‖point h (Fin.elim0 : Fin 0 → Fin N) Fin.elim0‖ = 1 := by
  have hg := hd.point_gram h (Fin.elim0 : Fin 0 → Fin N) Fin.elim0
    (positive_nil i Fin.elim0) (positive_nil i Fin.elim0)
  rw [hd.nil hm,Complex.ofReal_one] at hg
  have hs := (inner_self_eq_norm_sq (𝕜 := ℂ)
    (point h (Fin.elim0 : Fin 0 → Fin N) Fin.elim0)).symm.trans (congrArg Complex.re hg)
  rw [Complex.one_re] at hs
  nlinarith [norm_nonneg (point h (Fin.elim0 : Fin 0 → Fin N) Fin.elim0)]

/-- The common point family used by both the rotation and time arguments. -/
def points {μ : FieldLaw N} (hd : ChartDensity M K) (hm : RepresentsMoments μ M) :
    PointFamily h K where
  vector _ := point h
  gram a b _ _ hx hy := hd.point_gram h a b hx hy
  translate a _ hx := hd.point_translate h a hx
  vacuum_norm := hd.point_vacuum h hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
