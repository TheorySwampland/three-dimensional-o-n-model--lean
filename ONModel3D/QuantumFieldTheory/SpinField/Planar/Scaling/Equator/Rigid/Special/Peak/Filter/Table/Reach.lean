module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Table.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Law.Solution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Bright.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Quarter.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Keep
import Mathlib.Tactic.Positivity

/-! At one fixed disk radius the vacuum actions of positive contractions
supply a dense family of labels after applying the quarter modular power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table

open Filter Set Stress.Fixed
open Equator.Peak.Wall
open Equator.Peak.Wall.Width (output output_propagate)
open Selection.Threshold (Fiber)
open Thermal.Exclusion.Detection.Mixing (Priced borel borel_wave transition transition_bound)
open Thermal.Exclusion.Detection.Positive (Board size)
open Thermal.Exclusion.Detection
open Thermal.Exclusion.Detection.Positive.Cross (Frame)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open Thermal.Dose.Transport.Physical renaming radial → evolve
open UniqueCFT.Geometry.Wedge (Motion Flow)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open scoped Topology

variable {u : Ultrafilter ℕ} {P : Fiber} [CompleteSpace P.E]
    {C : Frame P (u : Filter ℕ)} {S : Thermal.Exclusion.Delete.Exterior.Motion P}
    {N : ℕ → ℕ} {X : ℕ → Observable} {a b t U : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {j : P.E → H} {x : H} {v o : P.E}

open Thermal.Dose.Transport.Physical (Stage Heated Geometric disc flow_symm
  value value_onto fiber)
open Thermal.Dose.Transport.Physical.Bright (Generates)
open Thermal.Dose.Transport.Physical.Quarter (atMid)
open UniqueCFT.Modular (standard)
open UniqueCFT.Geometry.Wedge (mem_conjugate)
open Real (log exp)

variable [CompleteSpace H] {M : Set ℂ → VonNeumannAlgebra H}
    {D : VonNeumannAlgebra H} {Ω : H} {V : Set H} {Θ : Conjugation H} {m : H →L[ℂ] H}
local notation "T" => unitRadial J l p

def Provides (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ) (b : ℝ) (j : P.E → H)
    (M : Set ℂ → VonNeumannAlgebra H) (Ω : H) (V : Set H) : Prop :=
  ∀ B ∈ M (disc b), ‖B‖ ≤ 1 → (∀ x ∈ V, B x ∈ V) →
    ∃ v, j v = B Ω ∧ Inserted C N b v

def Generated (C : Frame P (u : Filter ℕ)) (N : ℕ → ℕ) (j : P.E → H)
    (Θ J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (a : ℝ) : Prop :=
  ∀ W : Submodule ℝ H, IsClosed (W : Set H) →
    (∀ X U, 0 < U → Priced ↑u (fun n => room (N n)) X U →
      ∀ x, Represents C N j J l p a X x → x ∈ W) →
    ∀ x ∈ sublevel (unitRadial J l p) 3, Θ.act x = x → x ∈ W

variable (S₀ : Stage M D V Ω J Θ l p) (g : Geometric D J Θ l)
    (r : Thermal.Dose.Transport.Physical.Quarter.Reading (M (disc 1)) Ω J l p)
    (hc : Provides C N b j M Ω V) (hb : 0 < b)
include S₀ g r hc hb

omit [CompleteSpace P.E] in
theorem scaled {B : H →L[ℂ] H} (hB : B ∈ M (disc 1)) (hn : ‖B‖ ≤ 1)
    (hp : ∀ x ∈ V, B x ∈ V) :
    ∃ v, Inserted C N b v ∧
      p b (j v) = output J l p b (atMid (standard r.disk.1 r.disk.2) (B Ω)) := by
  let U := l (log b)
  let Y := U.conjStarAlgEquiv B
  have hy : Y ∈ M (disc b) := by
    have he := S₀.dilate (log b) 1 one_pos
    rw [Real.exp_log hb,mul_one] at he
    rw [← he,mem_conjugate]
    rw [show (l (log b)).conjStarAlgEquiv.symm Y = B from U.conjStarAlgEquiv.symm_apply_apply B]
    exact hB
  have hy' : ‖Y‖ ≤ 1 := (StarAlgEquiv.norm_map U.conjStarAlgEquiv B).trans_le hn
  have hpos (x) (hx : x ∈ V) : Y x ∈ V := by
    change l (log b) (B ((l (log b)).symm x)) ∈ V
    rw [flow_symm]
    exact S₀.scale_keeps g _ (hp _ (S₀.scale_keeps g _ hx))
  obtain ⟨v,hv,hv'⟩ := hc Y hy hy' hpos
  refine ⟨v,hv',?_⟩
  have he : j v = l (log b) (B Ω) := by
    rw [hv]
    change l (log b) (B ((l (log b)).symm Ω)) = _
    rw [flow_symm,S₀.fixed]
  have hs := S₀.heats.scale (log b) 1 zero_le_one (B Ω)
  rw [Real.exp_log hb,mul_one] at hs
  rw [he,← hs,r.time B hB,Heats.dilate_add,← Real.log_mul hb.ne' (by positivity),mul_comm b]
  rfl

theorem generates (h : Heated M D V Θ T m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))
    (hg : Generates (M (disc 1)) V) (he : Width.Evolution C S N j J l p)
    (ht : Current.BoundedTwist) (hn : Tendsto N u atTop) (hb' : b ≤ 1/128) (hba : b ≤ a) :
    Generated C N j Θ J l p a := by
  intro W hW hw
  have ha := hb.trans_le hba
  have hr : b/a ∈ Ioc (0:ℝ) 1 := ⟨div_pos hb ha,div_le_one_of_le₀ hba ha.le⟩
  let F := Ray.embedding h I hI
  let A := ((evolve J l p (b/a)).restrictScalars ℝ).comp F.toContinuousLinearMap
  let U := W.comap A.toLinearMap
  have hu : IsClosed (U : Set (fiber h I hI).E) := hW.preimage A.continuous
  have hs (x : H) (hx : Θ.act x = x) : evolve J l p (b/a) x ∈ W := by
    obtain ⟨v,rfl⟩ := value_onto h I hI hx
    have hspan : ∀ B ∈ M (disc 1), ‖B‖ ≤ 1 → (∀ y ∈ V, B y ∈ V) →
        ∃ z ∈ (U : Set (fiber h I hI).E), value h I hI z = atMid (standard r.disk.1 r.disk.2) (B Ω) := by
      intro B hB hnorm hp
      obtain ⟨w,hw',hv⟩ := scaled S₀ g r hc hb hB hnorm hp
      obtain ⟨z,hz⟩ := value_onto h I hI (r.real S₀ h hB hp)
      rw [← hz] at hv
      obtain ⟨D,hD,X,hX,hY⟩ := hw'.small he ht hn hb hb' hba hv
      exact ⟨z,hw X D hD hX _ hY,hz⟩
    have hv := hg.span h I hI r.disk (U : Set (fiber h I hI).E) hspan v
    rw [Submodule.span_eq,hu.submodule_topologicalClosure_eq] at hv
    exact hv
  intro x hx hx'
  have hl := levels_of_heated h
  have hpart (d : ℝ) : part T d x ∈ W := by
    have hf := hs _ (Law.part_real (Law.reflects S₀ h) hx' d)
    rw [layer_power S₀.heats (part_mem T d x) hr] at hf
    simpa only [inv_smul_smul₀ (Real.rpow_pos_of_pos hr.1 d).ne'] using
      W.smul_mem ((b/a)^d)⁻¹ hf
  rw [hl.sublevel_sum hx]
  exact W.sum_mem (fun d _ => hpart d)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Table
end
