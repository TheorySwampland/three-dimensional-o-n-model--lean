module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Euclidean tensor entries are real before the Wick factors are
introduced. Conjugation acts on the whole plane before compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation

open Filter MeasureTheory StatisticalMechanics NonGaussian CenterPlane
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Ultra
open Equator.Loop.Time.Light.Plane
open Equator.Plane.Bridge (Config)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction (scaled_ball)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Axis.Dilation.Reality (whole square_ae rows limit_vector)
open scoped Topology InnerProductSpace ComplexConjugate

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} {hν : IsFreeBoundaryState betaChi ν}
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ} {g : Grid hν U t}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (X : Column g)

local notation "H" => Hilbert hν (nested_le U hW) g.tends
local notation "Θ" => Axis.Dilation.Reality.plane hν (nested_le U hW) g.tends

theorem sandwich_real (hν : IsFreeBoundaryState betaChi ν) {F : Observable}
    (hF : IsBoundedObservable F) (a b : ℕ) (x y : Whole ν) :
    ⟪(whole ν).act x,sandwich hν hF a b ((whole ν).act y)⟫_ℂ =
      conj ⟪x,sandwich hν hF a b y⟫_ℂ := by
  rw [sandwich_inner,sandwich_inner,← integral_conj]
  refine integral_congr_ae ?_
  have he (z : Whole ν) : ⇑((whole ν).act z).val =ᵐ[ν.toMeasure] fun σ => conj (z.val σ) :=
    square_ae _ z.val
  have hs := Scaling.Thermal.Bond.shift_preserves hν (lift (a+b))
  filter_upwards [he x,hs.quasiMeasurePreserving.ae (he y)] with σ hx hy
  rw [hx,hy,map_mul,map_mul,Complex.conj_ofReal]

theorem op_real {Z : Table} {π : ℕ → Location → Site} {a b : ℝ}
    (h : Tame U (g.row π Z a b)) (y : H) :
    (Θ).act (g.op hW π Z a b y) = g.op hW π Z a b ((Θ).act y) := by
  have hreal (x z : H) : ⟪(Θ).act x,g.op hW π Z a b ((Θ).act z)⟫_ℂ =
      conj ⟪x,g.op hW π Z a b z⟫_ℂ := by
    obtain ⟨ξ,hξ⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
      (tendsto_nat_floor_atTop.comp g.tends) (toWhole hν hW g.tends x)
    obtain ⟨η,hη⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
      (tendsto_nat_floor_atTop.comp g.tends) (toWhole hν hW g.tends z)
    have hr (u : H) (v : sections (family ν)) (hv : vector U v = toWhole hν hW g.tends u) :
        vector U (rows (wholes ν) v) = toWhole hν hW g.tends ((Θ).act u) := by
      rw [toWhole_real,← hv,limit_vector]
    have hc := Complex.continuous_conj.continuousAt.tendsto.comp
      (limit_inner hν hW g.tends h hξ hη)
    refine tendsto_nhds_unique (limit_inner hν hW g.tends h (hr _ _ hξ) (hr _ _ hη)) (hc.congr ?_)
    intro i
    exact (sandwich_real hν (g.bounded π Z i) _ _ (ξ.val i) (η.val i)).symm
  refine ext_inner_left ℂ fun x => ?_
  rw [← (Θ).twice x,(Θ).inner_eq,hreal,inner_conj_symm]

theorem real (i j : Fin 3) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : H) :
    (Θ).act (cellValue hW X i j a b x) = cellValue hW X i j a b ((Θ).act x) := by
  let L := min a b / 32
  have hL : 0 < L := by unfold L; positivity
  have h₁ : 16*L < a := by unfold L; linarith only [ha,min_le_left a b]
  have h₂ : 16*L < b := by unfold L; linarith only [hb,min_le_right a b]
  have h := cell_limit hW X i j ha hb
  have hv (z : H) : Continuous (fun F : H →L[ℂ] H => F z) :=
    continuous_id.clm_apply continuous_const
  have hl := (((Θ).act.continuous.comp (hv x)).tendsto _).comp h
  refine tendsto_nhds_unique (hl.congr' ?_) (((hv ((Θ).act x)).tendsto _).comp h)
  filter_upwards [Ioo_mem_nhdsGT (half_pos hL)] with e he
  exact op_real hW (g.tame g.follows_cell hL.le
    (scaled_ball X.templates i j he.1 (by linarith only [he.2])) h₁ h₂) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Insert.Rotation
end
