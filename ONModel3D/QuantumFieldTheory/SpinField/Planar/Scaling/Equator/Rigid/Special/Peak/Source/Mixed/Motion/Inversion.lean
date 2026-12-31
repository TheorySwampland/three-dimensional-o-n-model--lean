module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Ward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Motion.Flow
public import UniqueCFT.Conformal.Kelvin.Test
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Translate transversely to the distinguished axis to avoid exceptional points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (v : Fin m → Symbol) (d : ℝ)

theorem acts_dense {g : Point 2 → Point 2} {k : Point 2 → ℝ}
    (hg : InjOn g {x | 0 < k x})
    (hc : ∀ x, 0 < k x → ContinuousAt g x)
    (hk : ∀ x, 0 < k x → ContinuousAt k x)
    (h : ∀ {z : Config 2 m}, Function.Injective z → (∀ i, z i 0 ≠ 0) →
      (∀ i, 0 < k (z i)) → A.H m v z = scales d k v z * A.H m v (g ∘ z)) :
    Acts A d g k v := by
  intro z hz hp
  let w := fun (s : ℝ) (i : Fin m) => s • QFTInfra.CFT.axis (0 : Fin 3) + z i
  have hi (s) : Function.Injective (w s) := fun _ _ e => hz (add_left_cancel e)
  have hi' : Function.Injective (g ∘ z) := fun i j e => hz (hg (hp i) (hp j) e)
  have hw (i) : Tendsto (fun s => w s i) (𝓝[≠] 0) (𝓝 (z i)) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [w,zero_smul,zero_add] using
      (ht.smul (tendsto_const_nhds (x := QFTInfra.CFT.axis (0 : Fin 3)))).add_const (z i)
  have hw' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ i, w s i 0 ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases he : z i 0 = 0
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa [w,QFTInfra.CFT.axis,he] using (show s ≠ 0 from hs)
    · exact (tendsto_pi_nhds.mp (hw i) 0).eventually_ne he
  have ht (i) : Tendsto (fun s => k (w s i)) (𝓝[≠] 0) (𝓝 (k (z i))) :=
    (hk _ (hp i)).tendsto.comp (hw i)
  have ht' : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ i, 0 < k (w s i) :=
    eventually_all.mpr fun i => (ht i).eventually (lt_mem_nhds (hp i))
  have hwg : Tendsto (fun s => g ∘ w s) (𝓝[≠] 0) (𝓝 (g ∘ z)) :=
    tendsto_pi_nhds.mpr fun i => (hc _ (hp i)).tendsto.comp (hw i)
  have hs : Tendsto (fun s => scales d k v (w s)) (𝓝[≠] 0) (𝓝 (scales d k v z)) :=
    tendsto_finsetProd _ fun i _ => (ht i).rpow_const (Or.inl (hp i).ne')
  have h₁ := ((A.read v).analytic hz).continuousAt.tendsto.comp
    (show Tendsto w (𝓝[≠] 0) (𝓝 z) from tendsto_pi_nhds.mpr hw)
  have h₂ := hs.mul (((A.read v).analytic hi').continuousAt.tendsto.comp hwg)
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [hw',ht'] with s he hp'
  exact h (hi s) he hp'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
end

/-! Identify the reflection in the translated special map with a single lattice sign. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (v : Fin m → Symbol) (d : ℝ)


theorem reflect_pole (x : Point 2) :
    (UniqueCFT.axisReflection pole).mulVec x = Mixed.cube (Equiv.refl _) ![true,true,false] x := by
  rw [UniqueCFT.axisReflection_mulVec,pole_dot]
  funext i
  fin_cases i <;> simp [Mixed.cube,Stress.direction,pole,QFTInfra.CFT.axis]; ring

theorem translated_pole {x : Point 2} (hx : x ≠ 0) :
    specialMap pole (x + pole) =
      -pole + Mixed.cube (Equiv.refl _) ![true,true,false] (UniqueCFT.Kelvin.inv x) := by
  rw [UniqueCFT.specialMap_translate pole_unit hx,reflect_pole,add_comm]
  rfl

theorem avoids_pole {x : Point 2} (hx : x 0 ≠ 0) (s : ℝ) :
    0 < specialDenom (s • pole) (x + pole) := by
  refine UniqueCFT.specialDenom_translate_pos pole_unit (fun r he => hx ?_) s
  simp [he,pole,QFTInfra.CFT.axis]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
end

/-! The infinitesimal axial Ward identity determines inversion for every separated word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point Config)
open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical NonGaussian
open UniqueCFT (sqLength specialMap specialDenom)
open scoped Topology

variable {m : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {u : Ultrafilter ℕ} {X : ℕ → Observable}
    (A : Table u ν t X) (ht : Tendsto t u atTop)
    (hν : IsFreeBoundaryState betaChi ν) (hx : Mixed.Scalar u t X)
    (v : Fin m → Symbol) (d : ℝ)

include ht hν hx

open UniqueCFT (sqLength_pos)

theorem acts_inversion (hK : SpecialWard A v d) :
    Acts A d UniqueCFT.Kelvin.inv (fun x => (sqLength x)⁻¹) v := by
  refine fun {z} => acts_dense A v d (k := fun x => (sqLength x)⁻¹) UniqueCFT.Kelvin.inv_bijective.1.injOn ?_ ?_ ?_
  · intro x hp
    refine (UniqueCFT.Kelvin.inv_smooth ?_).continuousAt
    intro he
    simp [he,sqLength] at hp
  · intro x hp
    have hc : ContinuousAt sqLength x := by unfold sqLength dotProduct; fun_prop
    exact hc.inv₀ (inv_pos.mp hp).ne'
  intro z hz h0 hp
  let y := fun i => z i + pole
  have hi : Function.Injective y := fun _ _ he => hz (add_right_cancel he)
  have he := along_pole A v d hK hi (fun i => avoids_pole (h0 i))
  have hy : A.H m v y = A.H m v z := by
    simpa only [y,add_comm pole] using A.translate ht hν hx v hz pole
  let w := Mixed.cube (Equiv.refl _) ![true,true,false] ∘ UniqueCFT.Kelvin.inv ∘ z
  have hi' : Function.Injective (UniqueCFT.Kelvin.inv ∘ z) := UniqueCFT.Kelvin.inv_bijective.1.comp hz
  have hw : specialMap pole ∘ y = fun i => -pole + w i :=
    funext fun i => translated_pole (fun h => h0 i (congrFun h 0))
  have hw' : Function.Injective w := (Mixed.cube_injective _ _).comp hi'
  have hc : A.H m v w = A.H m v (UniqueCFT.Kelvin.inv ∘ z) := A.cubic ht hν hx v hi' _ _
  rw [hy,hw,A.translate ht hν hx v hw',hc] at he
  rw [he,scales]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [show y i = z i + pole from rfl,UniqueCFT.specialDenom_translate_one pole_unit,
    Real.rpow_neg (inv_pos.mp (hp i)).le,Real.inv_rpow (inv_pos.mp (hp i)).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
