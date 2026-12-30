module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Borel
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Positivity

/-! Test a family of predictions against a vector given on each
intermediate plane. When the pairing stabilizes at large heights,
its value extends linearly to the full space of lattice families. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast

open Filter Set MeasureTheory
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel Local distance)
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Exclusion.Delete.Exterior (radius_limit)
open Equator.Peak.Wall.Width (Reading)
open scoped Topology InnerProductSpace

variable {u : Ultrafilter ℕ} {N r q : ℕ → ℕ} {X Y : ℕ → Observable} {a b s t D M : ℝ}
    {P : Fiber} {C : Frame P (u : Filter ℕ)}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : P.E →ₗᵢ[ℝ] H} {p : ℝ → H →L[ℂ] H} {x y : H}

open WallFilter (borel_add borel_smul)

variable [CompleteSpace P.E] [CompleteSpace H]
    {v : ℝ → H}

def realTest (j : P.E →ₗᵢ[ℝ] H) : H →L[ℝ] P.E :=
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  j.toContinuousLinearMap.adjoint

theorem realTest_inner (j : P.E →ₗᵢ[ℝ] H) (z : P.E) (x : H) :
    ⟪z,realTest j x⟫_ℝ = (⟪j z,x⟫_ℂ).re := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  exact j.toContinuousLinearMap.adjoint_inner_right _ _

theorem realTest_le (j : P.E →ₗᵢ[ℝ] H) (x : H) : ‖realTest j x‖ ≤ ‖x‖ := by
  rcases (norm_nonneg (realTest j x)).eq_or_lt with h|h
  · exact h.symm.trans_le (norm_nonneg _)
  have he := realTest_inner j (realTest j x) x
  rw [real_inner_self_eq_norm_sq,sq] at he
  refine le_of_mul_le_mul_left (he.trans_le ?_) h
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans_eq (by rw [j.norm_map]))

theorem test_limit (h : Reading C N j X t x) (hq : Tendsto (fun i => (q i:ℝ)/N i) u (𝓝 t))
    (y : H) : Tendsto (fun i => ⟪borel (q i) (X i),C.lift i (realTest j y)⟫_ℝ)
      u (𝓝 (⟪x,y⟫_ℂ).re) := by
  have hlim := inner_plane h hq (realTest j y)
  obtain ⟨z,rfl,_⟩ := h
  have he : (⟪j z,j (realTest j y)⟫_ℂ).re = ⟪z,realTest j y⟫_ℝ := by
    let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    exact j.inner_map_map _ _
  rwa [he,realTest_inner] at hlim

def Against (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ) (j : P.E →ₗᵢ[ℝ] H)
    (v : ℝ → H) (X : ℕ → Observable) (a : ℝ) : Prop :=
  (∀ᶠ i in u, IsBoundedObservable (X i)) ∧
  ∀ᶠ t : ℝ in atTop, Tendsto (fun i => ⟪borel ⌊t*N i⌋₊ (X i),C.lift i (realTest j (v t))⟫_ℝ)
    u (𝓝 a)

theorem Against.unique (h : Against C N j v X a) (g : Against C N j v X b) : a = b := by
  obtain ⟨_,ha,hb⟩ := (h.2.and g.2).exists
  exact tendsto_nhds_unique ha hb

theorem Against.add (h : Against C N j v X a) (g : Against C N j v Y b) :
    Against C N j v (X+Y) (a+b) := by
  refine ⟨(h.1.and g.1).mono fun _ hv => hv.1.add hv.2,?_⟩
  filter_upwards [h.2,g.2] with t ht gt
  refine (ht.add gt).congr' ?_
  filter_upwards [h.1,g.1] with i hi gi
  rw [Pi.add_apply,borel_add hi gi,inner_add_left]

theorem Against.smul (h : Against C N j v X a) (c : ℝ) :
    Against C N j v (c • X) (c*a) := by
  refine ⟨h.1.mono fun _ hi => hi.smul _,?_⟩
  filter_upwards [h.2] with t ht
  refine (ht.const_mul c).congr' ?_
  filter_upwards [h.1] with i hi
  rw [Pi.smul_apply,borel_smul hi,real_inner_smul_left]

theorem Against.zero : Against C N j v 0 0 := by
  have hz : IsBoundedObservable (0 : Observable) :=
    ⟨measurable_const,0,fun _ => (abs_zero).le⟩
  refine ⟨.of_forall fun _ => hz,.of_forall fun t => tendsto_const_nhds.congr fun i => ?_⟩
  have he := borel_smul hz 0 ⌊t*N i⌋₊
  rw [zero_smul,zero_smul] at he
  rw [Pi.zero_apply,he,inner_zero_left]

theorem functional (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ) (j : P.E →ₗᵢ[ℝ] H) (v : ℝ → H) :
    ∃ L : (ℕ → Observable) →ₗ[ℝ] ℝ, ∀ X a, Against C N j v X a → L X = a := by
  let E : Submodule ℝ (ℕ → Observable) :=
    { carrier := {X | ∃ a, Against C N j v X a}
      zero_mem' := ⟨0,Against.zero⟩
      add_mem' := by
        rintro X Y ⟨a,ha⟩ ⟨b,hb⟩
        exact ⟨_,ha.add hb⟩
      smul_mem' := by
        rintro c X ⟨a,ha⟩
        exact ⟨_,ha.smul c⟩ }
  choose f hf using (show ∀ X : E, ∃ a, Against C N j v X.val a from fun X => X.property)
  let F : E →ₗ[ℝ] ℝ :=
    { toFun := f
      map_add' := fun X Y => (hf (X+Y)).unique ((hf X).add (hf Y))
      map_smul' := fun c X => (hf (c • X)).unique ((hf X).smul c) }
  obtain ⟨L,hL⟩ := F.exists_extend
  refine ⟨L,fun X a ha => ?_⟩
  let Z : E := ⟨X,a,ha⟩
  exact (show L X = f Z from LinearMap.congr_fun hL Z).trans ((hf Z).unique ha)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Forecast
end
