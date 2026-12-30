module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Position.Ride
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Ray.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Mirror.Word.Distant

/-! One normalization and one distance simultaneously prepare both
endpoints on the far side of a coordinate cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open CenterPlane
open Stiffness.Markov (level lower upper mirror reindex)
open scoped ComplexConjugate ComplexInnerProductSpace

open UniqueCFT.Entropy
open Time (TestedSpan)
open scoped Real

open Recovery.Plane.Sheet.Mirror (onSide_offset)
open Recovery.Plane.Sheet.Mirror.Word (nearer)
open Recovery.Plane.Cone.Position (offset2)
open Recovery.Plane.Cone.Ray (Beyond count_limit)
open Cone.Position (transport transport_vacuum travel fixed_transport)
open Assembly (tested_one)
open Ultra (sections)

variable {χ : ℕ → Band} {t : ℕ → ℝ} {U : Ultrafilter ℕ}

theorem distant (ht : Tendsto t U atTop) (i : Fin 2) (b : Bool)
    {m : ℕ → ℤ} {D : ℝ} (hm : ∀ᶠ n in U, |(m n:ℝ)| ≤ D*Real.exp (t n))
    {ξ : sections (family χ)} (hξ : Discrete χ t ξ) :
    ∃ C R : ℝ, 0 < C ∧ ∀ p, Beyond U t R p → ∀ᶠ n in U,
      Damped (χ n) b i.succ (m n) ((C:ℂ)⁻¹ • (travel χ i b p ξ).val n) := by
  induction hξ with
  | vacuum =>
    refine ⟨1,0,zero_lt_one,fun p _ => .of_forall fun n => ?_⟩
    change Damped (χ n) b i.succ (m n) (((1:ℝ):ℂ)⁻¹ • transport (χ n) (offset2 i b (p n)) (unitVector (χ n)))
    rw [unitVector,transport_vacuum,Complex.ofReal_one,inv_one,one_smul]
    exact damped_vacuum (tested_one (χ n) b i.succ_ne_zero (m n))
  | @delay ξ hx s hs ih =>
    obtain ⟨C,R,hC,h⟩ := ih
    refine ⟨C,R,hC,fun p hp => ?_⟩
    filter_upwards [h p hp,(count_limit ht hs).eventually_gt_atTop 0] with n hn hk
    exact moved_delay hn hk
  | @insert ξ hx s hs T hT ih =>
    obtain ⟨C,R,hC,h⟩ := ih
    obtain ⟨S,K,_,hK,hread⟩ := hT
    refine ⟨C*K,max R (S+D+1),mul_pos hC hK,fun p hp => ?_⟩
    filter_upwards [h p (nearer (le_max_left _ _) hp),nearer (le_max_right _ _) hp,hm,
      ht.eventually_ge_atTop 0,(count_limit ht hs).eventually_gt_atTop 0] with n hn hp' hm' ht' hk
    obtain ⟨B,hB,hT⟩ := hread n
    have hside := onSide_offset hB i b (m n) (p n) hm' hp' ht'
    exact moved_insert hn (fixed_transport (χ n) (offset2 i b (p n)) hT) hside hK hk

theorem prepared (χ : ℕ → Band)
    {U : Ultrafilter ℕ} {t : ℕ → ℝ} (ht : Tendsto t U atTop) {m : ℕ → ℤ} {D : ℝ}
    (hm : ∀ᶠ i in U, |(m i : ℝ)| ≤ D * Real.exp (t i))
    {ξ η : sections (family χ)} (hξ : Discrete χ t ξ) (hη : Discrete χ t η) :
    ∃ C E R : ℝ, 0 < C ∧ 0 < E ∧
      ∀ (p q : ℕ → ℕ), Beyond U t R p → Beyond U t R q → ∀ᶠ i in U,
        Prepared (χ i) false (0 : Fin 2).succ (m i)
          ((C : ℂ)⁻¹ • (travel χ 0 false p ξ).val i) ∧
        Prepared (χ i) false (0 : Fin 2).succ (m i)
          ((E : ℂ)⁻¹ • (travel χ 0 false q η).val i) := by
  obtain ⟨C, R₁, hC, hp⟩ := distant ht 0 false hm hξ
  obtain ⟨E, R₂, hE, hq⟩ := distant ht 0 false hm hη
  have haxis : (0 : Fin 2).succ ≠ 0 := Fin.succ_ne_zero _
  refine ⟨C, E, max R₁ R₂, hC, hE, fun p q hp' hq' => ?_⟩
  filter_upwards [hp p (nearer (le_max_left _ _) hp'),
    hq q (nearer (le_max_right _ _) hq')] with i hi hj
  have h := Assembly.tested_one (χ i) false haxis (m i)
  exact ⟨prepare haxis h hi, prepare haxis h hj⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word
end
