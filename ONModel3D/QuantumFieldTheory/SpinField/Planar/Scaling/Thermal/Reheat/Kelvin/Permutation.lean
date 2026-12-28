module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin.Scale

/-! A permutation of equal charges leaves the numerator unchanged.
The analytic nonvanishing argument cancels the common numerator even
at configurations where its own value could vanish. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin

open Critical Critical.Interaction Filter QFTInfra.Foundation
open FirstZero.Ball (Away)
open Reheat.Reconstruction (ends signed_reindex)
open scoped Topology

variable {S : LatticeFamily} {P : FieldLaw 2} {η c C r : ℝ} {m : ℕ}
    {X : Config 2 (m+m)} {π : Equiv.Perm (Fin (m+m))}

theorem permute (hS : IsRawField S) (hP : P ∈ family S)
    (hπ : ends m ∘ π = ends m) (hi : Function.Injective X) :
    Reconstruction.value P (X ∘ π) = Reconstruction.value P X := by
  obtain ⟨b,a,z,h⟩ := hP
  exact tendsto_nhds_unique_of_eventuallyEq
    (h.signed_limit hS (ends m) (hi.comp π.injective)) (h.signed_limit hS (ends m) hi)
    (Eventually.of_forall (signed_reindex π hπ b a z X))

theorem widen (hS : IsRawField S) (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c)
    (hP : P ∈ family S) (hm : 1 ≤ m) (hi : Function.Injective X)
    {f g : Config 2 (m+m) → ℝ} (hf : ContinuousAt f X) (hh : ContinuousAt g X)
    (he : ∀ᶠ Y in 𝓝 X, Reconstruction.value P Y ≠ 0 → f Y = g Y) : f X = g X := by
  by_contra hn
  have hd := (hf.sub hh).eventually_ne (sub_ne_zero.mpr hn)
  let W := {Y : Config 2 (m+m) | Function.Injective Y ∧ Reconstruction.value P Y = 0}
  have hw : Sparse.Patch W := by
    refine ⟨fun _ hy => hy.1,X,hi,?_⟩
    filter_upwards [(UniqueCFT.isOpen_distinct_config _).eventually_mem hi,hd,he] with y hy hy' hy''
    exact subset_closure (show y ∈ W from ⟨hy,Classical.byContradiction fun h => hy' (sub_eq_zero.mpr (hy'' h))⟩)
  have hj : Function.Injective (![Pi.single 0 1,0] : Config 2 2) := by
    apply Matrix.injective_pair_iff_ne.mpr
    intro e
    simpa using congrFun e 0
  obtain ⟨_,_,hr,hk,ha⟩ := Sparse.reconstructs hS hP
  have hu := (Sparse.half hS hg hη hc hP).trans_ne (by norm_num : (1:ℝ) / 2 ≠ 0)
  obtain ⟨_,_,_,h⟩ := hP
  obtain ⟨y,hy,hny⟩ := hw.nonzero (Sparse.tracks hS h) hr hk ha hj (a := ![0,0]) hu hm
  exact hny hy.2

theorem Stable.cross (h : Stable P m r) (hS : IsRawField S)
    (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hP : P ∈ family S) (hm : 1 ≤ m) (hr : 0 < r)
    (hπ : ends m ∘ π = ends m) (hi : Function.Injective X) (hz : Away X) :
    product P (r • X) * product P (X ∘ π) = product P X * product P (r • (X ∘ π)) := by
  have hp := (hg.orbit hη hc hC hS hP).strict.positive
  have inj {Y : Config 2 (m+m)} (hy : Function.Injective Y) : Function.Injective (r • Y) :=
    fun _ _ e => hy (smul_right_injective _ hr.ne' e)
  have ha {Y : Config 2 (m+m)} (hy : Function.Injective Y) (ha : Away Y) :
      Reconstruction.value P (r • Y) * product P Y = Reconstruction.value P Y * product P (r • Y) :=
    (div_eq_div_iff (positive hS hP hp (inj hy)).ne' (positive hS hP hp hy).ne').mp (h Y hy ha)
  have hc₁ : ContinuousAt (fun Y : Config 2 (m+m) => product P (r • Y)) X :=
    (analytic_product hS hP (inj hi)).continuousAt.comp (f := fun Y => r • Y) (by fun_prop)
  have ht : Continuous (fun Y : Config 2 (m+m) => Y ∘ π) :=
    continuous_pi fun i => continuous_apply (π i)
  have hc₂ : ContinuousAt (fun Y : Config 2 (m+m) => product P (Y ∘ π)) X :=
    (analytic_product hS hP (hi.comp π.injective)).continuousAt.comp (f := fun Y => Y ∘ π) ht.continuousAt
  have hc₃ : ContinuousAt (fun Y : Config 2 (m+m) => product P (r • (Y ∘ π))) X :=
    (analytic_product hS hP (inj (hi.comp π.injective))).continuousAt.comp
      (f := fun Y => r • (Y ∘ π)) (ht.const_smul r).continuousAt
  refine widen hS hg hη hc hP hm hi (hc₁.mul hc₂)
    ((analytic_product hS hP hi).continuousAt.mul hc₃) ?_
  filter_upwards [(UniqueCFT.isOpen_distinct_config _).eventually_mem hi,
    Equator.Rigid.Reflect.near hz] with Y hY hZ hn
  have h₁ := ha hY hZ
  have h₂ := ha (hY.comp π.injective) (fun i => hZ (π i))
  rw [show r • (Y ∘ π) = (r • Y) ∘ π from rfl,permute hS hP hπ (inj hY),permute hS hP hπ hY] at h₂
  apply mul_left_cancel₀ hn
  change Reconstruction.value P Y * (product P (r • Y) * product P (Y ∘ π)) =
    Reconstruction.value P Y * (product P Y * product P ((r • Y) ∘ π))
  rw [← mul_assoc,← h₁,mul_assoc,mul_comm (product P Y),← mul_assoc,h₂]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Kelvin
