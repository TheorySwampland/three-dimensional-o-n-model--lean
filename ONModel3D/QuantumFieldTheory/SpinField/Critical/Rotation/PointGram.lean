module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Bump
public import NonzeroQFT.InsertionPoint

/-! Reflected products of independently shrinking probes on the
positive chart. Each row keeps its own labels and its own radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Metric Set
open scoped Topology InnerProductSpace
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (exists_realTensor IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest unitBumpTest_add
    shiftProbe shiftProbe_apply coordinateFieldMirror coordinateFieldMirror_reflect_isometry)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (FieldMirror)

variable {N : ℕ+} {M : MomentFamily N} {K : Kernel N}
  {i : Fin 3} {k l : ℕ} {x : Config 2 k} {y : Config 2 l}
  {f : Fin k → RealTest} {g : Fin l → RealTest}

def mirrorPair (i : Fin 3) (x : Config 2 k) (y : Config 2 l) : Config 2 (k+l) :=
  Fin.append (fun j => (coordinateFieldMirror i).reflect (x j)) y

theorem Positive.pair (hx : Positive i x) (hy : Positive i y) :
    mirrorPair i x y ∈ chart (k+l) := by
  have he : (fun j => mirrorPair i x y j i) =
      Fin.append (fun j => -(x j i)) (fun j => y j i) := by
    funext a
    refine Fin.addCases (fun j => ?_) (fun j => ?_) a
    · simp [mirrorPair,coordinateFieldMirror]
    · simp [mirrorPair]
  refine ⟨i,?_⟩
  rw [he,Fin.append_injective_iff]
  exact ⟨fun _ _ h => hx.2 (neg_injective h),hy.2,fun a b =>
    ne_of_lt ((neg_lt_zero.mpr (hx.1 a)).trans (hy.1 b))⟩

def mirrorTest (i : Fin 3) (f : Fin k → RealTest) (g : Fin l → RealTest) :
    Fin (k+l) → RealTest :=
  Fin.append (fun j => (coordinateFieldMirror i).reflectTest (f j)) g

theorem reflected_productTest (i : Fin 3) (f : Fin k → RealTest) (g : Fin l → RealTest) :
    Reconstruction.reflectedTensor (coordinateFieldMirror i).reflect
      (productTest f) (productTest g) = productTest (mirrorTest i f g) := by
  ext z
  rw [Reconstruction.reflectedTensor_spec _ _ _ _,productTest_apply,productTest_apply,
    productTest_apply,Fin.prod_univ_add]
  simp only [mirrorTest,Fin.append_left,Fin.append_right,FieldMirror.reflectTest_apply,
    Complex.conj_ofReal,Complex.ofReal_mul]

theorem mirrorTest_bumps {r s : ℝ}
    (hf : ∀ j, IsUnitBumpAt (f j) (x j) r) (hg : ∀ j, IsUnitBumpAt (g j) (y j) s)
    (i : Fin 3) :
    ∀ j, IsUnitBumpAt (mirrorTest i f g j) (mirrorPair i x y j) (max r s) := by
  rw [Fin.forall_fin_add]
  constructor
  · intro j
    simp only [mirrorTest,mirrorPair,Fin.append_left]
    exact ((hf j).reflect_of_isometry (coordinateFieldMirror_reflect_isometry i)).mono
      (le_max_left _ _)
  · intro j
    simp only [mirrorTest,mirrorPair,Fin.append_right]
    exact (hg j).mono (le_max_right _ _)

theorem positive_support {r : ℝ} (hr : 0 ≤ r) (hx : ∀ j, r < x j i)
    (hf : ∀ j, IsUnitBumpAt (f j) (x j) r) :
    tsupport ⇑(productTest f) ⊆ half (coordinateFieldMirror i) k := by
  intro z hz a
  have h₀ := mem_closedBall.mp (productTest_support hr hf hz)
  have h₁ := (dist_le_pi_dist (z a) (x a) i).trans ((dist_le_pi_dist z x a).trans h₀)
  rw [Real.dist_eq] at h₁
  change 0 < z a i
  linarith [(abs_le.mp h₁).1,hx a]

variable (h : Reflected M (coordinateFieldMirror i))

open Classical in
/-- Only values with positive-side support are used in the limits. -/
def smearing (a : Fin k → Fin N) (f : Fin k → RealTest) : h.gram.Space :=
  if he : tsupport ⇑(productTest f) ⊆ half (coordinateFieldMirror i) k then
    h.gram.vector ⟨k,a,productTest f,he⟩ else 0

theorem smearing_of_support (a : Fin k → Fin N)
    (he : tsupport ⇑(productTest f) ⊆ half (coordinateFieldMirror i) k) :
    smearing h a f = h.gram.vector ⟨k,a,productTest f,he⟩ := dite_eq_left he

theorem smearing_gram (a : Fin k → Fin N) (b : Fin l → Fin N)
    (hf : tsupport ⇑(productTest f) ⊆ half (coordinateFieldMirror i) k)
    (hg : tsupport ⇑(productTest g) ⊆ half (coordinateFieldMirror i) l) :
    ⟪smearing h a f,smearing h b g⟫_ℂ =
      M (k+l) (Fin.append a b) (productTest (mirrorTest i f g)) := by
  rw [smearing_of_support h a hf,smearing_of_support h b hg,h.gram.inner_vector,
    ← reflected_productTest]
  rfl

theorem Positive.eventually_support (hx : Positive i x) {ι : Type*} {u : Filter ι}
    {F : ι → Fin k → RealTest} {r : ι → ℝ}
    (hr : Tendsto r u (𝓝 0))
    (hf : ∀ᶠ d in u, ∀ j, IsUnitBumpAt (F d j) (x j) (r d)) :
    ∀ᶠ d in u, tsupport ⇑(productTest (F d)) ⊆ half (coordinateFieldMirror i) k := by
  have hmax : Tendsto (fun d => max (r d) 0) u (𝓝 0) := by
    simpa using hr.max (tendsto_const_nhds (x := (0:ℝ)))
  filter_upwards [hf,eventually_all.mpr fun j => hmax.eventually_lt_const (hx.1 j)]
    with d hd hlt
  exact positive_support (le_max_right _ _) hlt (fun j => (hd j).mono (le_max_left _ _))

theorem ChartDensity.gram_limit (hd : ChartDensity M K) (a : Fin k → Fin N) (b : Fin l → Fin N)
    (hx : Positive i x) (hy : Positive i y)
    {ι : Type*} {u : Filter ι} {F : ι → Fin k → RealTest} {G : ι → Fin l → RealTest}
    {r s : ι → ℝ} (hr : Tendsto r u (𝓝 0)) (hs : Tendsto s u (𝓝 0))
    (hf : ∀ᶠ d in u, ∀ j, IsUnitBumpAt (F d j) (x j) (r d))
    (hg : ∀ᶠ d in u, ∀ j, IsUnitBumpAt (G d j) (y j) (s d)) :
    Tendsto (fun d => ⟪smearing h a (F d),smearing h b (G d)⟫_ℂ) u
      (𝓝 (K (k+l) (Fin.append a b) (mirrorPair i x y) : ℂ)) := by
  have hm : Tendsto (fun d => max (r d) (s d)) u (𝓝 0) := by simpa using hr.max hs
  have ht := hd.product_limit (Fin.append a b) (hx.pair hy)
    (fun d => mirrorTest i (F d) (G d)) _ hm
    ((hf.and hg).mono fun d hd => mirrorTest_bumps hd.1 hd.2 i)
  apply ht.congr'
  filter_upwards [hx.eventually_support hr hf,hy.eventually_support hs hg] with d ha hb
  exact (smearing_gram h a b ha hb).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
