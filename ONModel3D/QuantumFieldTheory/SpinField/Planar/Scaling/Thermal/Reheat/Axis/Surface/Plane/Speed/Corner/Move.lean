module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Spatial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Mirror.Word.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Move
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Exchange
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Corner.Move

/-! Conjugate spatially translated readings by the coordinate swap.
A spatial shift carries the inserted time block to the same shift
of its sample function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


open Lower.Symmetry (Flip)
open Lower.Corner (along along_zero swap_along swap_neg shift_comp observed_shift)
open Surface.Plane.Speed.Symmetry (flip flip_apply_unitary flip_mul spatial_flip)
open Light.Frequency (displacedSample)
open CenterPlane
open Stiffness.Markov (lower upper)
open Recovery.Plane.Sheet.Mirror.Time (Bounded project readLp readLp_ae)
open Mirror.Time (Block)
open scoped ComplexConjugate

def carried (β : Band)
    (P : Whole β →L[ℂ] Whole β) (i j : ℕ) : Whole β →L[ℂ] Whole β :=
  Cone.spatial β (along i j) (along_zero i j) * P *
    Cone.spatial β (-(along i j)) (by simp)

def Both (β : Band)
    (m n : ℤ) (x : Whole β) : Prop :=
  Mirror.Word.Prepared β false (0 : Fin 2).succ m x ∧
    Mirror.Word.Prepared β false (0 : Fin 2).succ n (Symmetry.unitary Flip.swap β x)

section
variable (β : Band)

local notation "J" => Symmetry.unitary Flip.swap β

theorem carried_flip (P : Whole β →L[ℂ] Whole β) (i j : ℕ) :
    flip β (carried β P i j) = carried β (flip β P) j i := by
  simp only [carried,flip_mul,spatial_flip,swap_neg,swap_along]

private theorem step_pow_unitary (n : ℕ) (x : Whole β) :
    (step β ^ n) (J x) = J ((step β ^ n) x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [pow_succ',mul_apply_eq_comp,ih,Symmetry.commute]

theorem sample_flip (P Q : Whole β →L[ℂ] Whole β) (x y : Whole β)
    (N i j : ℕ) (l : ℤ) :
    displacedSample (step β) (carried β (flip β P) j i) (flip β Q) (J x) (J y) N l =
      displacedSample (step β) (carried β P i j) Q x y N l := by
  rw [← carried_flip]
  by_cases h : 0 ≤ l
  · simp only [displacedSample,ite_eq_left h,mul_apply_eq_comp,step_pow_unitary,
      flip_apply_unitary,LinearIsometryEquiv.inner_map_map]
  · simp only [displacedSample,ite_eq_right h,mul_apply_eq_comp,step_pow_unitary,
      flip_apply_unitary,LinearIsometryEquiv.inner_map_map]

end

variable {β : Band}

private theorem project_move {A : Set Site} {U : Config → ℂ} (v : Site) (hv : v 0 = 0)
    (h : Measurable[observed 2 A] U) (hb : Bounded U)
    (h' : Measurable[observed 2 A] (U ∘ shift v)) :
    project (readLp (XY.freeState β) (U ∘ shift v) h' (hb.comp _)) = Cone.spatial β v hv (project (readLp (XY.freeState β) U h hb)) := by
  have hLp : readLp (XY.freeState β) (U ∘ shift v) h' (hb.comp _) = Cone.bulkTranslate β v (readLp (XY.freeState β) U h hb) := by
    apply Lp.ext
    exact (readLp_ae (XY.freeState β) _ h' (hb.comp _)).trans
      (((Cone.bulkTranslate_ae β v _).trans
        ((shift_preserves β v).quasiMeasurePreserving.ae_eq_comp (readLp_ae (XY.freeState β) U h hb))).symm)
  rw [hLp]
  exact (Cone.spatial_project β v hv _).symm

theorem block_move {P : Whole β →L[ℂ] Whole β} (a : Block β P) (v : Site) (hv : v 0 = 0) :
    ∃ b : Block β (Cone.spatial β v hv * P * Cone.spatial β (-v) (by simp [hv])),
      b.value = a.value ∘ shift v := by
  have hneg : (-v) 0 = 0 := by simp [hv]
  have hs (w : Site) (hw : w 0 = 0) (x : Site) : (w+x) 0 = x 0 := by simp [hw]
  have hblock : Measurable[observed 2 (upper 0 0 ∩ lower 0 1)] (a.value ∘ shift v) :=
    observed_shift v (fun x hx => by
      change (0 ≤ (v+x) 0) ∧ (v+x) 0 ≤ 1
      rw [hs v hv]
      exact hx) a.measurable
  refine ⟨⟨a.value ∘ shift v, hblock, a.bounded.comp _, ?_⟩, rfl⟩
  intro U V hU hV bU bV
  let U' := U ∘ shift (-v)
  let V' := V ∘ shift (-v)
  have hU' : Measurable[observed 2 (lower 0 0)] U' :=
    observed_shift (-v) (fun x hx => by
      change (-v+x) 0 ≤ 0
      rwa [hs (-v) hneg]) hU
  have hV' : Measurable[observed 2 (upper 0 1)] V' :=
    observed_shift (-v) (fun x hx => by
      change 1 ≤ (-v+x) 0
      rwa [hs (-v) hneg]) hV
  let H (σ : Config) := star (U' σ) * a.value σ * V' σ
  have hH : Measurable H := by
    change Measurable (fun σ => conj (U' σ) * a.value σ * V' σ)
    exact ((Complex.continuous_conj.measurable.comp (hU'.mono (observed_le 2 _) le_rfl)).mul
      (a.measurable.mono (observed_le 2 _) le_rfl)).mul (hV'.mono (observed_le 2 _) le_rfl)
  have hp := shift_preserves β v
  have hm := integral_map (μ := (XY.freeState β).toMeasure) hp.measurable.aemeasurable hH.aestronglyMeasurable
  rw [hp.map_eq] at hm
  calc
    _ = ∫ σ, H (shift v σ) ∂(XY.freeState β).toMeasure := by
      apply integral_congr_ae (.of_forall fun σ => ?_)
      simp only [H, U', V', Function.comp_apply, shift_comp, add_neg_cancel]
      have hz : shift (0 : Site) σ = σ := by funext i; simp [shift]
      rw [hz]
    _ = ∫ σ, H σ ∂(XY.freeState β).toMeasure := hm.symm
    _ = inner ℂ (project (readLp (XY.freeState β) U' hU' (bU.comp _))) (P (project (readLp (XY.freeState β) V' hV' (bV.comp _)))) :=
      a.inserts U' V' hU' hV' (bU.comp _) (bV.comp _)
    _ = _ := by
      rw [project_move (β := β) (-v) hneg hU bU hU',
        project_move (β := β) (-v) hneg hV bV hV', Cone.spatial_inner β (-v) hneg]
      simp only [neg_neg, mul_apply_eq_comp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Corner
end
