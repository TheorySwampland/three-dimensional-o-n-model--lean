module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Live.Endpoint.Compare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Drift.Jump.Read
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cap.Tube

/-! The square sum of the later means of earlier corrected tables, onset/last.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last

open MeasureTheory Matrix Finset Report Ladder Endpoint


open Ladder.Walk (Entry)
open Schatten (norm top)

variable {Ω V : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K k j d J m : ℕ}
  {T : Walk μ K} {Q : V → Ω → ℝ} {ξ : Record K}

def meanAt (T : Walk μ K) (Q : V → Ω → ℝ) (j k : ℕ) (ξ : Record K) (x : Entry V) :=
  T.mean k ξ (T.reading Q j ξ x)

theorem Ratio.square (h : Ratio T j k ξ) {F : Ω → ℝ} (hF : Walk.Tame μ F) :
    (T.mean k ξ F)^2 ≤ 8 * T.wide j ξ (fun ω => F ω^2) := by
  have h₁ := T.mean_mul_sq_le (k := k) (ξ := ξ) hF (Walk.Tame.const 1)
  simp only [one_pow,mul_one,Walk.mean_one h.nonzero] at h₁
  exact h₁.trans (h.upper hF.sq fun _ => sq_nonneg _)

theorem Ratio.sum_sq {Y : Type} [Fintype Y] [DecidableEq Y] (h : Ratio T j k ξ)
    (hQ : ∀ x, Walk.Tame μ (Q x)) (w : Y → ℝ) (a : Y → Entry V) :
    ∑ y, (w y * meanAt T Q j k ξ (a y))^2 ≤
      8 * top (groupMatrix w a (T.pairTable Q j ξ)) := by
  let Z := fun y ω => w y * T.reading Q j ξ (a y) ω
  have hZ (y) : Walk.Tame μ (Z y) := (Walk.Tame.const _).mul (T.tame_reading hQ j ξ (a y))
  let W := fun ω => T.shadow j ξ ω / T.mass j ξ
  have hW : Integrable W μ := (T.shadow_integrable j ξ).div_const _
  have he : groupMatrix w a (T.pairTable Q j ξ) = Cap.moment μ W Z := by
    ext x y
    simp only [groupMatrix,Cap.moment,Walk.pairTable,Walk.wide,of_apply]
    rw [← mul_div_assoc,← integral_const_mul,← integral_div]
    exact integral_congr_ae (ae_of_all _ fun ω => by unfold Z W; ring)
  refine Schatten.sum_sq_le_top (by norm_num) fun x => ?_
  let F := fun ω => ∑ y, x y * Z y ω
  have hF : Walk.Tame μ F := Walk.tame_sum _ fun y _ => (Walk.Tame.const _).mul (hZ y)
  have h₁ : x ⬝ᵥ (fun y => w y * meanAt T Q j k ξ (a y)) = T.mean k ξ F := by
    have h₂ : (fun ω => T.density k ξ ω * F ω) =
        fun ω => ∑ y, x y * (T.density k ξ ω * Z y ω) := by
      funext ω
      unfold F
      rw [mul_sum]
      exact sum_congr rfl fun y _ => by ring
    conv_rhs =>
      rw [Walk.mean,h₂,integral_finsetSum _ (fun y _ =>
        ((hZ y).integrable (T.density_integrable k ξ)).const_mul _),sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,mul_div_assoc]
    exact congrArg (x i * ·) (T.mean_scale (k := k) (ξ := ξ) (F := T.reading Q j ξ (a i)) (w i)).symm
  have h₂ : x ⬝ᵥ groupMatrix w a (T.pairTable Q j ξ) *ᵥ x = T.wide j ξ (fun ω => F ω^2) := by
    rw [he,Cap.moment_dot hW hZ,Walk.wide,← integral_div]
    exact integral_congr_ae (ae_of_all _ fun ω => by unfold F W; ring)
  rw [h₁,h₂]
  exact h.square hF

variable [Fintype V] [DecidableEq V]

theorem Ratio.lowMass {l : Fin K} (h : Ratio T l.val k ξ)
    (hQ : ∀ x, Walk.Tame μ (Q x)) {site : Fin K → V} (Λ : Ladder.Insert.Scale V)
    (hL : d < Λ.L) (hJ : d ≤ J) (I : Option (Set V)) :
    Joint.lowMass site m l I (fun x : Fin d → V => meanAt T Q l k ξ ⟨d,x⟩) ≤
      ((d.factorial:ℝ) * (Λ.v^d)^2) * (8 * norm 4
        (Schatten.lift (n := Cell J K V) Report.final
          (labelWeight site m Λ.A Λ.L Λ.T Λ.height Λ.v I) Report.table l
          (T.pairTable Q l ξ))) := by
  have h₁ := h.sum_sq hQ (present site m J Λ l I) Report.table
  rw [group_present] at h₁
  exact (Joint.lowMass_le hL hJ _).trans (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left (Schatten.top_le_norm (by norm_num) _) (by norm_num)))
    (by positivity))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint.Last
end
