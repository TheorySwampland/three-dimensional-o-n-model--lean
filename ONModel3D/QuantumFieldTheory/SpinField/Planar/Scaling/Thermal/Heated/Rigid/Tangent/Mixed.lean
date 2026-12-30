module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Rescale
import ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold.Free

/-! At a vanishing dose the covariance of a separated magnetic word
with one thermal bond agrees with its critical value. The bond may
be displaced from the origin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Collision Finset Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Insertion (Base centered centered_continuous centered_mean)
open Exterior.Forest (Spaced)
open Dose.Prediction (Clear)
open Reheat (row)
open Detect (Row)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {M R r : ℕ} {t δ C D A : ℝ} {z : Fin 2 → LatticeBond}

open Insertion (rowed mark)
open Exterior (gridWord)

variable {Q : FieldLaw 2} {u n : ℕ → ℕ} {hu : ∀ i, 0 < u i} {s : ℕ → ℝ}
    {k : ℕ} {X : Config 2 (k+k)} {x : ℕ → Fin (k+k) → Site}
    {Z : Config 2 1} {w : ℕ → Fin 1 → LatticeBond} {j : Fin 1 → Fin 3}

def bondWord (μ : State) (z : Fin 1 → LatticeBond) (y : Fin (k+k) → Site) :=
  ∫ σ, mark μ z σ * Heat.cosine (gridWord y) σ ∂μ.toMeasure

theorem rowed_eq (ν : State) (S : LatticeFamily) (p : RealTest) (hR : 0 < R) (s : ℝ)
    (z : Fin 1 → LatticeBond) (y : Fin (k+k) → Site) :
    rowed ν S p R hR s z (position (reciprocal R hR) ∘ y) =
      -(Unit.p ν R)⁻¹ * ((probeUnit ν S p (reciprocal R hR)).val^(k+k) *
        bondWord (row (Unit.T ν) s R) z y) := by
  have hc : Collision.cell (reciprocal R hR) ∘ position (reciprocal R hR) ∘ y = y :=
    funext fun i => Insertion.cell_position _ _
  rw [rowed,bondWord]
  apply congrArg (-(Unit.p ν R)⁻¹ * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  rw [Exterior.insertion,hc,Equator.Rigid.factor,← pow_mul,two_mul,mul_left_comm]
  rfl

theorem interior_mark (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hs : Tendsto s atTop (𝓝[≥] 0))
    (hi : Function.Injective (Fin.append Z X)) (hb : ∀ i, ‖Fin.append Z X i‖ < 1)
    (hz : Exterior.marks u hu w Z j)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i) atTop (𝓝 X)) :
    Tendsto (fun i => (Unit.p ν (u i))⁻¹ *
      ((probeUnit ν S p (reciprocal (u i) (hu i))).val^(k+k) *
        (bondWord (row (Unit.T ν) (s i) (u i)) (w i) (x i) - bondWord ν (w i) (x i))))
        atTop (𝓝 0) := by
  obtain ⟨a,_,ha⟩ := b.doses hm
  have hc := ha u hu hm
  have ht (M) : Exterior.total (a M) 0 ≠ 0 := by rw [vacuum_value (hc M)]; exact one_ne_zero
  obtain ⟨hs',hs₀⟩ := tendsto_nhdsWithin_iff.mp hs
  obtain ⟨_,h₁,h₂⟩ := b.row_limit hm hm hi hb ⟨hz,hx⟩ ⟨hz,hx⟩ hc hc ht hs₀
    (.of_forall fun _ => le_rfl) hs' (tendsto_const_nhds (x := (0:ℝ)))
  have h := h₂.sub h₁
  rw [sub_self] at h
  refine h.congr fun i => ?_
  have hr : row (Unit.T ν) 0 (u i) = ν := by
    rw [row,temperature,zero_div,sub_zero]
    exact (free_unique b.free NonGaussian.Threshold.free_at_chi).symm
  rw [rowed_eq,rowed_eq,hr]
  ring

theorem ambient_mark (b : Base ν S hS p) (hm : b.Mesh Q u hu)
    (hn : ∀ i, 0 < n i) (h : Tendsto (fun i => (u i:ℝ) / n i) atTop (𝓝 0))
    (hi : Function.Injective (Fin.append Z X)) (hz : Exterior.marks u hu w Z j)
    (hx : Tendsto (fun i => position (reciprocal (u i) (hu i)) ∘ x i) atTop (𝓝 X)) :
    Tendsto (fun i => (Unit.p ν (u i))⁻¹ *
      ((probeUnit ν S p (reciprocal (u i) (hu i))).val^(k+k) *
        (bondWord (row (Unit.T ν) 1 (n i)) (w i) (x i) - bondWord ν (w i) (x i))))
        atTop (𝓝 0) := by
  let W := Fin.append Z X
  obtain ⟨v,hv,hv',hvn,c,_,_,hc,hc',he,hw,hP⟩ := enlarge b hm h ‖W‖
  obtain ⟨s,hs,hβ⟩ := small_temp b hv hn hvn
  have hy : Tendsto (fun i => position (reciprocal (v i) (hv i)) ∘ x i) atTop (𝓝 (c • X)) :=
    (hx.const_smul c).congr fun i => funext fun l => (he i _).symm
  have ha : Exterior.marks v hv w (c • Z) j :=
    ⟨hz.1,(hz.2.const_smul c).congr fun i => funext fun l => (he i _).symm⟩
  have hf : Fin.append (c • Z) (c • X) = c • W := by
    funext i
    induction i using Fin.addCases with
    | left i => simp only [Pi.smul_apply,W,Fin.append_left]
    | right i => simp only [Pi.smul_apply,W,Fin.append_right]
  have hj : Function.Injective (Fin.append (c • Z) (c • X)) := by
    rw [hf]
    exact fun _ _ hh => hi (smul_right_injective _ hc.ne' hh)
  have hb (i) : ‖Fin.append (c • Z) (c • X) i‖ < 1 := by
    rw [hf,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc.le]
    exact (mul_le_mul_of_nonneg_left (norm_le_pi_norm W i) hc.le).trans_lt hc'
  have ht := (hP.mul (hw.pow (k+k))).mul (interior_mark b hv' hs hj hb ha hy)
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hβ] with i hi'
  have hr : row (Unit.T ν) (s i) (v i) = row (Unit.T ν) 1 (n i) := congrArg XY.freeState hi'
  rw [hr,div_pow]
  have hp := Unit.p_pos b.free (v i)
  have hu' := Unit.p_pos b.free (u i)
  have hw' : 0 < (probeUnit ν S p (reciprocal (v i) (hv i))).val := (probeUnit ..).property
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
