module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Stationary.Projection.Response

/-! Summing the position-wise response gives a formal linear
operator. Each coefficient vanishes on the real root-gradient kernel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period

open Reference Reference.LocalTest Reference.Action Reference.Action.Series
open Meet.Reading Meet.Reading.Orbit Meet.Reading.Orbit.Insertion
open Meet.Reading.Orbit.Insertion.Variation
open Meet.Restart.Layer (gradient shiftMap)
open Center Finset Module MvPowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {A ι : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype ι] [DecidableEq ι] {q : Letters A} {m : ℕ} {K : Channel (width m) A}
    {hk : K.push q = q} {e : Estimates hk}
    {S : ℕ → Finset Site} {h : Series ι (regular hk)} {h₀ : term 0 h = 0}
    {T U : (ι →₀ ℕ) → Module.End ℝ (regular hk)}
    (he : Screen e) (hh : Homogeneous q)
    (hS : S = cubes.box ∨ ∃ i, S = puncture i)
    (hT : Predicts (weight_box e h h₀) S T) (f : regular hk)

omit [Fintype ι] in
theorem sum_coefficient_exists (he : Screen e)
    (hS : S = cubes.box ∨ ∃ i, S = puncture i)
    (hT : Predicts (weight_box e h h₀) S T) (d : ι →₀ ℕ) (g : regular hk) :
    ∃ G : regular hk, HasSum (fun x => (covariance T f (shiftMap hk hh x g) d).val) G.val := by
  rcases hS with hbox | ⟨i,hi⟩
  · subst S
    obtain ⟨G,hG,_⟩ := (absolute he hh (h₀ := h₀) hT.approaches f g d).2
    exact ⟨G,hG⟩
  · subst S
    obtain ⟨G,hG,_⟩ := (absolute_missing he hh (h₀ := h₀) hT.approaches f g d).2
    exact ⟨G,hG⟩

def summedCoefficient (d : ι →₀ ℕ) : Module.End ℝ (regular hk) where
  toFun g := (sum_coefficient_exists hh f he hS hT d g).choose
  map_add' g v := by
    apply Subtype.ext
    let G := fun w => (sum_coefficient_exists hh f he hS hT d w).choose
    have hG (w) : HasSum (fun x => (covariance T f (shiftMap hk hh x w) d).val) (G w).val :=
      (sum_coefficient_exists hh f he hS hT d w).choose_spec
    refine (hG (g+v)).unique (((hG g).add (hG v)).congr_fun fun x => ?_)
    simp only [← covarianceLinear_apply,map_add,Submodule.coe_add]
  map_smul' a g := by
    apply Subtype.ext
    let G := fun w => (sum_coefficient_exists hh f he hS hT d w).choose
    have hg : HasSum (fun x => (covariance T f (shiftMap hk hh x g) d).val) (G g).val :=
      (sum_coefficient_exists hh f he hS hT d g).choose_spec
    have hσ := (a • ContinuousLinearMap.id ℝ (Hilbert q)).hasSum hg
    refine (sum_coefficient_exists hh f he hS hT d (a • g)).choose_spec.unique
      (hσ.congr_fun fun x => ?_)
    simp only [smul_apply,ContinuousLinearMap.id_apply,
      ← covarianceLinear_apply,map_smul,Submodule.coe_smul_of_tower]

omit [Fintype ι] in
theorem summedCoefficient_hasSum (d : ι →₀ ℕ) (g : regular hk) :
    HasSum (fun x => (covariance T f (shiftMap hk hh x g) d).val)
      (summedCoefficient he hh hS hT f d g).val :=
  (sum_coefficient_exists hh f he hS hT d g).choose_spec

def summedResponse :
    Series ι (regular hk) →ₗ[MvPowerSeries ι ℝ] Series ι (regular hk) :=
  lift (summedCoefficient he hh hS hT f)

omit [Fintype ι] in
theorem summedResponse_hasSum (w : Series ι (regular hk)) (d : ι →₀ ℕ) :
    HasSum (fun x => (term d (covarianceSeries T hh f x w)).val)
      (term d (summedResponse he hh hS hT f w)).val := by
  simp_rw [covarianceSeries_term,Submodule.coe_sum]
  rw [summedResponse,lift_term,Submodule.coe_sum,Finsupp.sum_antidiagonal_swap d
    (fun a b => (summedCoefficient he hh hS hT f a (term b w)).val)]
  exact hasSum_sum fun a _ => summedCoefficient_hasSum he hh hS hT f a.2 (term a.1 w)

theorem summedResponse_partial (j : ι) :
    summedResponse he hh hS hT f (seriesPartial j h) =
      seriesPartial j (ofFn fun b => T b f) := by
  apply Series.ext
  intro d
  exact Subtype.ext ((summedResponse_hasSum he hh hS hT f (seriesPartial j h) d).unique
    (posterior_partial_sum he hh hS h₀ hT j f d))

omit [Fintype ι] in
theorem summedCoefficient_kernel
    (hU : Predicts (weight_box e h h₀) cubes.box U)
    (j : ι) (d : ι →₀ ℕ) :
    LinearMap.ker (gradient hh e 0) ≤ LinearMap.ker (summedCoefficient he hh hS hT f d) := by
  intro g hg
  have hg' : gradient hh e 0 g = 0 := LinearMap.mem_ker.mp hg
  apply LinearMap.mem_ker.mpr
  apply Subtype.ext
  refine (summedCoefficient_hasSum he hh hS hT f d g).unique ?_
  rcases hS with hbox | ⟨i,hi⟩
  · subst S
    obtain ⟨V,hV⟩ := hT.deleted 0
    exact (posterior_derivative_kernel he hh h₀ hT 0 hV hg' j d f).1
  · subst S
    exact (posterior_derivative_kernel he hh h₀ hU i hT hg' j d f).2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period
end
