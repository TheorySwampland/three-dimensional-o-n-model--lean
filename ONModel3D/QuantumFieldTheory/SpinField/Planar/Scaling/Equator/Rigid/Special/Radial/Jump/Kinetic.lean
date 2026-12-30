module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Magnetic.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Element.Result
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Differentiating a weak matrix element of a plane letter uses continuity of the heated letter on just one side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump

open Critical Filter MeasureTheory StatisticalMechanics NonGaussian
open Axis.Purity.Insert (Grid Column germ)
open Axis.Probe (Letter Traces)
open Equator.Loop.Time
open Light.Plane (nested_le origin localNet Hilbert)
open Planar.Recovery.Plane (Realization space)
open Planar.Recovery.Plane.Embedding (j j_heat j_vacuum)
open Planar.Recovery.Plane.Cone.Physical (translation)
open UniqueCFT.Geometry.Wedge (Motion)
open scoped Topology InnerProductSpace

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {Y : Ξ → Field 2}
    (r : Realization ρ ν.toMeasure g.Q π Y (Element.sample g))
    (hn : g.Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    {M : MomentFamily 2} {hm : RepresentsMoments g.Q M}

local notation "v₀" => nested_le U hW
local notation "Ω" => origin hν v₀ g.tends
local notation "J₀" => j r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale
local notation "G₀" => Recovery.Plane.Physical.ground hν g.raw g.vanishing g.limit hn g.large hW g.speed g.scale
local notation "R₀" => travel (translation hν hW g.tends)
local notation "κ" => (fun a : ℝ => Light.Plane.time hν v₀ g.tends ((a:ℂ)*Complex.I))

variable {m n : ℕ} {x : Fin m → ℝ} {y : Fin n → ℝ} {a b e q : ℝ}
    {L : Fin m → Letter} {B : Fin n → Letter} {c : Letter}

open Radial.Magnetic (actor actor_apply Reads act)
local notation "P" => fun d : ℝ => Planar.Recovery.Plane.Embedding.translation hν g.raw
  g.vanishing g.limit (Pi.single 0 d)
local notation "H" => Hilbert hν v₀ g.tends

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem weak_inner {u v f : ℝ → E} {u' v' x : E}
    (hu : HasDerivAt u u' 0) (hv : HasDerivAt v v' 0) (hf : ContinuousAt f 0)
    (he : ∀ᶠ s in 𝓝 0, ⟪u 0,f s⟫_ℂ = ⟪x,v s⟫_ℂ) :
    HasDerivAt (fun s => ⟪u s,f s⟫_ℂ) (⟪u',f 0⟫_ℂ + ⟪x,v'⟫_ℂ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hu hv ⊢
  refine ((hu.inner (𝕜 := ℂ) (hf.tendsto.mono_left nhdsWithin_le_nhds)).add
    ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) hv)).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with s hs
  simp only [slope_def_module,← Complex.coe_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,inner_sub_left,inner_sub_right,hs,he.self_of_nhds,smul_eq_mul]
  ring

end

variable (T : Traces hm) (c : Letter)

theorem actor_heat (ha : 0 < a) (u : space g.Q) :
    actor J₀ T c (κ a (J₀ u)) = J₀ (act T c (P a u)) := by
  rw [j_heat r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale ha,actor_apply]

theorem actor_symmetric (ha : 0 < a) (hb : 0 < b) (u v : space g.Q) :
    ⟪κ a (J₀ u),actor J₀ T c (κ b (J₀ v))⟫_ℂ =
      ⟪actor J₀ T c (κ a (J₀ u)),κ b (J₀ v)⟫_ℂ := by
  rw [actor_heat hW r hn T c hb,actor_heat hW r hn T c ha,
    j_heat r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale ha,
    j_heat r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale hb,
    (J₀).inner_map_map,(J₀).inner_map_map]
  have ht {d : ℝ} (hd : 0 < d) := Magnetic.act_heat r hν g.raw g.vanishing g.limit hn g.large v₀
    g.speed g.scale g.probe g.cluster T c hd
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := P a u)).inner (𝕜 := ℂ) (ht hb v))
    (((ht ha u).inner (𝕜 := ℂ) (tendsto_const_nhds (x := P b v))).congr fun k => ?_)
  let A := T.op c (Axis.Probe.level_pos k)
  have hs : A.adjoint = A := (T.op_self c _).star_eq
  change ⟪A (P a u),P b v⟫_ℂ = ⟪P a u,A (P b v)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right A,hs]

theorem actor_continuous (hb : 0 < b) (v : space g.Q) :
    ContinuousAt (fun e => actor J₀ T c (κ (b-e) (J₀ v))) 0 := by
  obtain ⟨A,hA⟩ := Magnetic.act_map r hν g.raw g.vanishing g.limit hn g.large
    v₀ g.speed g.scale g.probe g.cluster T c (half_pos hb)
  let Z := (J₀).toContinuousLinearMap ∘L A ∘L (J₀).toContinuousLinearMap.adjoint
  have hZ (u : space g.Q) : Z (J₀ u) = actor J₀ T c (κ (b/2) (J₀ u)) := by
    rw [actor_heat hW r hn T c (half_pos hb),← hA]
    have hh : (J₀).toContinuousLinearMap.adjoint (J₀ u) = u :=
      DFunLike.congr_fun (J₀).adjoint_comp_self u
    change J₀ (A ((J₀).toContinuousLinearMap.adjoint (J₀ u))) = _
    rw [hh]
  have hcont : ContinuousAt (fun e => κ (b/2-e) (J₀ v)) 0 := by
    have hd := Passage.heat_derivative (plane_clock hν hW g.tends)
      (show 0 < b/2-0 by linarith) (J₀ v)
    exact (hd.comp_const_sub _ _).continuousAt
  refine (Z.continuous.continuousAt.comp hcont).congr ?_
  filter_upwards [gt_mem_nhds (half_pos hb)] with e he
  have h := DFunLike.congr_fun ((plane_clock hν hW g.tends).add (b/2) (b/2-e)
    (half_pos hb).le (sub_nonneg.mpr he.le)) (J₀ v)
  rw [show b/2+(b/2-e) = b-e by ring] at h
  change Z (κ (b/2-e) (J₀ v)) = actor J₀ T c (κ (b-e) (J₀ v))
  rw [h]
  change _ = actor J₀ T c (κ (b/2) (κ (b/2-e) (J₀ v)))
  rw [j_heat r hν g.raw g.vanishing g.limit hn g.large v₀ g.speed g.scale (sub_pos.mpr he),hZ]

theorem kinetic (ha : 0 < a) (hb : 0 < b) (u v : space g.Q) :
    HasDerivAt (fun e => ⟪κ (a+e) (J₀ u),actor J₀ T c (κ (b-e) (J₀ v))⟫_ℂ)
      (-(⟪energy (time R₀) (κ a (J₀ u)),actor J₀ T c (κ b (J₀ v))⟫_ℂ -
        ⟪actor J₀ T c (κ a (J₀ u)),energy (time R₀) (κ b (J₀ v))⟫_ℂ)) 0 := by
  have hu := (Passage.heat_derivative (plane_clock hν hW g.tends)
    (show 0 < a+0 by simpa using ha) (J₀ u)).comp_const_add a 0
  have hv := (Passage.heat_derivative (plane_clock hν hW g.tends)
    (show 0 < b-0 by simpa using hb) (J₀ v)).comp_const_sub b 0
  have hi : ∀ᶠ e in 𝓝 0,
      ⟪κ (a+0) (J₀ u),actor J₀ T c (κ (b-e) (J₀ v))⟫_ℂ =
      ⟪actor J₀ T c (κ a (J₀ u)),κ (b-e) (J₀ v)⟫_ℂ := by
    filter_upwards [gt_mem_nhds hb] with e he
    rw [add_zero]
    exact actor_symmetric hW r hn T c ha (sub_pos.mpr he) u v
  have hd := weak_inner hu hv (actor_continuous hW r hn T c hb v) hi
  simp only [add_zero,sub_zero,neg_neg,inner_neg_left] at hd
  rw [neg_sub,sub_eq_neg_add]
  exact hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
