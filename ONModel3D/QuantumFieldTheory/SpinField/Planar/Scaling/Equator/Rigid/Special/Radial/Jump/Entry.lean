module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump.Energy
import Mathlib.Tactic.Ring

/-! Read the two orders of the physical stress insertion in one set of Euclidean variables. The minus sign is the time component of the Wick rotation. -/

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

variable {T : Traces hm} {u v : space g.Q} (X : Column g)

theorem between (hx : ∀ i, 0 ≤ x i) (hi : Function.Injective x)
    (hy : ∀ i, 0 ≤ y i) (hj : Function.Injective y)
    (hu : Radial.Magnetic.Reads T L x u) (hv : Radial.Magnetic.Reads T B y v)
    (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    ⟪R₀ (-(0,z)) (J₀ u),(germ hW X).op 0 a b (R₀ (-(0,z)) (J₀ v))⟫_ℂ =
      -(sheet (Element.G X) g.Q (Fin.append L B) (gap x y a b) 0 z : ℂ) := by
  have ht := Element.element g hW r hn hx hi hy hj hu hv X ha hb 0 z
  rw [← (R₀ (-(0,z))).inner_map_map] at ht
  have hh (w : H) : R₀ (-(0,z)) (R₀ (0,z) w) = w :=
    (congrArg (R₀ (-(0,z))) ((travel_shift _).symm (0,z) w).symm).trans
      ((R₀ (-(0,z))).apply_symm_apply _)
  rw [hh] at ht
  rw [Axis.Purity.Insert.germ_zero,_root_.neg_apply,inner_neg_right]
  rw [show (-(0,z) : ℝ × ℂ) = (0,-z) by simp] at ht ⊢
  exact congrArg Neg.neg ht

variable (hx : Separated x) (hy : Separated y)
    (hu : Radial.Magnetic.Reads T L x u) (hv : Radial.Magnetic.Reads T B y v)
    (c : Letter) (ha : 0 < a) (hb : 0 < b) (he : 0 < e)

include hx hy hu hv ha hb he

theorem negative (z : ℂ) :
    Passage.point (germ hW X) (κ a (J₀ u)) (actor J₀ T c (κ b (J₀ v))) e 0 (0,z) =
      -(sheet (Element.G X) g.Q (join L B c) (surround x y (a+2*e) b) (-e) z : ℂ) := by
  have h (w : H) : κ a ((germ hW X).op 0 e e w) =
      (germ hW X).op 0 (a+e) e w :=
    DFunLike.congr_fun ((germ hW X).left 0 he he ha.le) w
  rw [Passage.point,actor_heat hW r hn T c hb,← plane_commute hν hW g.tends a ha.le,
    plane_symm hν hW g.tends a ha,h,
    between hW r hn X hx.nonneg hx.2 (hy.lifted hb).cons_nonneg (hy.lifted hb).cons_injective
      hu (reads_cons hn hy hv c hb) (add_pos ha he) he z,
    sheet_left X hx hy ha hb L B c he z]

theorem positive (z : ℂ) :
    Passage.point (germ hW X) (actor J₀ T c (κ a (J₀ u))) (κ b (J₀ v)) e 0 (0,z) =
      -(sheet (Element.G X) g.Q (join L B c) (surround x y a (b+2*e)) e z : ℂ) := by
  have h (w : H) : (germ hW X).op 0 e e (κ b w) =
      (germ hW X).op 0 e (b+e) w :=
    DFunLike.congr_fun ((germ hW X).right 0 he he hb.le) w
  rw [Passage.point,actor_heat hW r hn T c ha,← plane_commute hν hW g.tends b hb.le,h,
    between hW r hn X (hx.lifted ha).snoc_nonneg (hx.lifted ha).snoc_injective hy.nonneg hy.2
      (reads_snoc hn hx hu c ha) hv he (add_pos hb he) z,
    sheet_right X hx hy ha hb L B c he z]

theorem plane_read (q : ℝ) :
    Passage.plane q (Passage.turn (germ hW X) (κ a (J₀ u)) (κ b (J₀ v))
      (actor J₀ T c (κ a (J₀ u))) (actor J₀ T c (κ b (J₀ v))) e) =
      -((∫ z, plateAt q z * (sheet (Element.G X) g.Q (join L B c) (surround x y (a+2*e) b) (-e) z -
        sheet (Element.G X) g.Q (join L B c) (surround x y a (b+2*e)) e z) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal,← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only [Passage.turn]
  rw [negative hW r hn X hx hy hu hv c ha hb he z,positive hW r hn X hx hy hu hv c ha hb he z,
    Complex.ofReal_mul,Complex.ofReal_sub,← Complex.coe_smul,smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Jump
