module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Kinetic
import Mathlib.Tactic.Linarith

/-! The derivative of the Euclidean central time agrees with the difference of the two physical energy forms. -/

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

variable {T : Traces hm} {u v : space g.Q}
    (hx : Separated x) (hy : Separated y) (hu : Radial.Magnetic.Reads T L x u) (hv : Radial.Magnetic.Reads T B y v)
    (c : Letter) (ha : 0 < a) (hb : 0 < b)

include hn hx hu ha

theorem reads_cons :
    Radial.Magnetic.Reads T (Fin.cons c L) (Fin.cons 0 (lift x a)) (act T c (P a u)) :=
  (Radial.Magnetic.Reads.prefix hν g.raw g.probe g.cluster
    (Radial.Magnetic.Reads.shift hν g.raw g.vanishing g.limit hn g.probe g.cluster hu hx.nonneg ha) c).1

theorem reads_snoc :
    Radial.Magnetic.Reads T (Fin.snoc L c) (Fin.snoc (lift x a) 0) (act T c (P a u)) := by
  intro w
  rw [reads_cons hn hx hu c ha w]
  refine integral_congr_ae (.of_forall fun ω => ?_)
  conv_lhs =>
    simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  conv_rhs =>
    simp only [Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last]
  rw [mul_comm (T.read c.color c.level c.point.2 _)]

include hy hv hb

theorem pair_motion :
    ⟪κ a (J₀ u),actor J₀ T c (κ b (J₀ v))⟫_ℂ =
      (moment g.Q (join L B c) (surround x y a b) : ℂ) := by
  rw [actor_heat hW r hn T c hb,plane_symm hν hW g.tends a ha,← gap_zero]
  have h := Element.element_pair g hW r hn hx.nonneg hx.2 (hy.lifted hb).cons_nonneg
    (hy.lifted hb).cons_injective hu (reads_cons hn hy hv c hb)
    (show 0 < a+0 by simpa using ha)
  rw [add_zero] at h
  exact h

theorem energy (X : Column g) :
    ⟪Radial.energy (time R₀) (κ a (J₀ u)),actor J₀ T c (κ b (J₀ v))⟫_ℂ -
      ⟪actor J₀ T c (κ a (J₀ u)),Radial.energy (time R₀) (κ b (J₀ v))⟫_ℂ =
        -(slope g.Q (join L B c) (surround x y a b) (center m n) : ℂ) := by
  have h₁ := kinetic hW r hn T c ha hb u v
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
    (continuous_motion X hx hy ha hb (join L B c))
  have he : (fun e => ⟪κ (a+e) (J₀ u),actor J₀ T c (κ (b-e) (J₀ v))⟫_ℂ) =ᶠ[𝓝 0]
      ((Complex.ofRealCLM : ℝ →L[ℝ] ℂ) ∘
        fun e => moment g.Q (join L B c) (surround x y (a+e) (b-e))) := by
    filter_upwards [Ioo_mem_nhds (neg_neg_of_pos ha) hb] with e he
    exact pair_motion hW r hn hx hy hu hv c (by linarith [he.1]) (sub_pos.mpr he.2)
  exact neg_eq_iff_eq_neg.mp (h₁.unique (h₂.congr_of_eventuallyEq he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
