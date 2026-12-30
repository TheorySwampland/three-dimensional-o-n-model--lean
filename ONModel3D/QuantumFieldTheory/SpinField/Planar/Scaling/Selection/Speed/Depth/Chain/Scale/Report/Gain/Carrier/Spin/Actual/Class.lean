module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Channel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two classes which are kept by every level. The hidden functions are
continuous, symmetric and centered. The private changes are continuous,
colored and have total mass zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction Meet Reference
open NonGaussian (betaChi)
open Recovery.Letter (Tag.Color)
open Recovery.Letter.Restart (Mask.update)
open Recovery.Letter.Restart.Symmetry (Space site site_box)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

/-- Continuous symmetric functions with mean zero. -/
def Even (ν : ProbabilityMeasure Ω) : Set (Ω → ℝ) := {X | X ∈ Balanced turn ν ∧ Continuous X}

variable {ν : ProbabilityMeasure Ω} {X Y : Ω → ℝ}

theorem Even.bounded (h : X ∈ Even ν) : IsBoundedObservable X := .of_continuous h.2

theorem Even.sub (hX : X ∈ Even ν) (hY : Y ∈ Even ν) : (fun σ => X σ-Y σ) ∈ Even ν := by
  refine ⟨⟨fun a σ => congrArg₂ (· - ·) (hX.1.1 a σ) (hY.1.1 a σ),?_⟩,hX.2.sub hY.2⟩
  rw [integral_sub ((Even.bounded hX).integrable _) ((Even.bounded hY).integrable _),hX.1.2,hY.1.2,
    sub_self]

theorem Even.wall (hν : IsFreeBoundaryState betaChi ν) (h : X ∈ Even ν) (r : ℕ) :
    fromWall r X ∈ Even ν := by
  refine ⟨⟨fun a σ => ?_,?_⟩,Recovery.Layer.Match.continuous_wall betaChi _ h.2⟩
  · refine (turn_average a (r-1) h.2.measurable σ).symm.trans ?_
    exact congrArg (fun Z : Ω → ℝ => gibbsAverage (box (r-1)) Z σ) (funext (h.1.1 a))
  · exact (StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs hν)
      (box (r-1)) ((Even.bounded h).integrable ν)).symm.trans h.1.2

private theorem site_smul (g : Space) (t : ℕ) (x : Site) : site g (t • x) = t • site g x := by
  rw [Spin.site_signed]
  funext i
  simp only [QFTInfra.Lattice.MaximalCorrelation.signedPermutation,Pi.smul_apply,nsmul_eq_mul]
  ring

theorem Even.gather (hν : IsFreeBoundaryState betaChi ν) (h : X ∈ Even ν) (t m : ℕ) :
    gather t m X ∈ Even ν := by
  refine ⟨⟨fun a σ => ?_,?_⟩,continuous_finsetSum _ fun e _ =>
    h.2.comp (StatisticalMechanics.continuous_shift _)⟩
  · refine sum_bij (fun e _ => site a.1⁻¹ e) (fun e he => (site_box _ _ _).mp he)
      (fun e _ e' _ he => (site a.1⁻¹).injective he) (fun e he => ?_) fun e _ => ?_
    · refine ⟨(site a.1⁻¹).symm e,(site_box a.1⁻¹ _ _).mpr ?_,(site a.1⁻¹).apply_symm_apply e⟩
      rwa [(site a.1⁻¹).apply_symm_apply e]
    · rw [turn_shift,h.1.1,site_smul]
  · unfold Spin.gather
    rw [integral_finsetSum _ fun e _ => (shift_bounded (Even.bounded h) (t • e)).integrable _]
    refine sum_eq_zero fun e _ => ?_
    have hT := (NonGaussian.Threshold.state_of_free hν).stationary (t • e)
    refine Eq.trans ?_ h.1.2
    conv_rhs => rw [← hT.map_eq]
    exact (integral_map hT.measurable.aemeasurable h.2.measurable.aestronglyMeasurable).symm

theorem descend_even {E : Type*} (hν : IsFreeBoundaryState betaChi ν) {low : E → Ω → ℝ} {x : E}
    (hl : low x ∈ Even ν) (hX : X ∈ Even ν) (m t u : ℕ) : descend m t u low x X ∈ Even ν :=
  Even.wall hν (Even.gather hν (Even.sub hX hl) t m) u

variable {A : Type} [Fintype A] {V W : Ω → A × Recovery.Letter.Tag.Bits → ℝ} {ℓ : ℕ}

theorem tangent_add (hV : Gain.Tangent ℓ V) (hW : Gain.Tangent ℓ W) :
    Gain.Tangent ℓ fun σ a => V σ a+W σ a := by
  refine ⟨fun a => (hV.continuous a).add (hW.continuous a),
    fun a σ τ e => congrArg₂ (· + ·) (hV.support a e) (hW.support a e),fun σ => ?_,
    fun g U hU σ b => ?_⟩
  · rw [sum_add_distrib,hV.zero,hW.zero,add_zero]
  · rw [sum_add_distrib,sum_add_distrib,hV.color g U hU σ b,hW.color g U hU σ b]

private theorem place {v : Site} {r : ℕ} (hr : r ≤ ℓ) (hv : v ∈ box (ℓ-r)) :
    StatisticalMechanics.move v (box r) ⊆ box ℓ := by
  intro x hx
  have h₁ := (Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box v x r).mp hx
  have h₂ := mem_box_norm.mp hv
  refine mem_box_norm.mpr ?_
  rw [Nat.cast_sub hr] at h₂
  have h₃ : ‖x‖ ≤ ‖x-v‖+‖v‖ := by simpa using norm_add_le (x-v) v
  linarith only [h₁,h₂,h₃]

/-- The change caused by new walls is an admissible private change, if the
reference law does not look at the colors. -/
theorem spread_tangent (hν : IsFreeBoundaryState betaChi ν)
    {P : Recovery.Letter.Sensor (A × Recovery.Letter.Tag.Bits) 0 ℓ}
    (ha : Recovery.Letter.Tag.Aligned ℓ P.read)
    (hc : ∀ i a, Continuous fun σ => (P.read σ i).mass a)
    {c : Law (A × Recovery.Letter.Tag.Bits)} (hflat : ∀ a b b', c.mass (a,b) = c.mass (a,b')) {r : ℕ}
    (hr₀ : 1 ≤ r) (hr : r ≤ ℓ) (hY : Y ∈ Even ν) (hs : DependsOn Y (box r : Set Site))
    (D : Finset Site) : Gain.Tangent ℓ (spreadChange (reader P) c ℓ r D Y) := by
  have hW := Even.wall hν hY r
  have hWs : DependsOn (fromWall r Y) (box r : Set Site) := wall_support hY.2.measurable hs hr₀ le_rfl
  have hcell : (box ℓ : Set Site) = (Stress.Fixed.Construction.Mesh.Root.Block.tile 0 ℓ 0 : Set Site) := by
    ext x
    rw [Finset.mem_coe,Finset.mem_coe,Stress.Fixed.Construction.Mesh.Root.Block.tile,
      Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,mem_box_norm]
    simp [Stress.Fixed.Construction.Mesh.Root.Block.center]
  refine ⟨fun a => ?_,fun a => ?_,spreadChange_zero _ _ _ _ _ _,fun g U hU σ b => ?_⟩
  · refine continuous_const.mul (continuous_finsetSum _ fun v _ => ?_)
    unfold shiftChange
    split_ifs
    · exact ((hc 0 a).sub continuous_const).mul ((hY.2.comp (StatisticalMechanics.continuous_shift v)).sub
        (hW.2.comp (StatisticalMechanics.continuous_shift v)))
    · exact continuous_const
  · intro σ τ e
    refine congrArg ((_:ℝ)⁻¹*·) (sum_congr rfl fun v _ => ?_)
    unfold shiftChange
    split_ifs with hv
    · have hin : ∀ x ∈ StatisticalMechanics.move v (box r), σ x = τ x := fun x hx => e x (place hr hv hx)
      have h₁ : ((reader P).read σ 0).mass a = ((reader P).read τ 0).mass a :=
        P.support 0 a fun x hx => e x (hcell.symm ▸ hx)
      rw [h₁,show Y (θ v σ) = Y (θ v τ) from shift_dependsOn hs v hin,
        show fromWall r Y (θ v σ) = fromWall r Y (θ v τ) from shift_dependsOn hWs v hin]
    · rfl
  · obtain ⟨w,hw⟩ := turn_color g hU
    have hv (v : Site) (Z : Ω → ℝ) (hZ : Z ∈ Even ν) :
        Z (θ v (StatisticalMechanics.PhaseDiagram.rotateConfig U σ)) = Z (θ v σ) := by
      have h₁ : θ v (StatisticalMechanics.PhaseDiagram.rotateConfig U σ) =
          StatisticalMechanics.PhaseDiagram.rotateConfig U (θ v σ) := rfl
      rw [h₁,← hw,hZ.1.1]
    have hm : ∑ a, ((reader P).read (StatisticalMechanics.PhaseDiagram.rotateConfig U σ) 0).mass
        (a,g.bits b) = ∑ a, ((reader P).read σ 0).mass (a,b) := ha.rotated g U hU σ 0 b
    unfold spreadChange
    rw [← mul_sum,← mul_sum,sum_comm,sum_comm (s := univ)]
    refine congrArg ((_:ℝ)⁻¹*·) (sum_congr rfl fun v _ => ?_)
    unfold shiftChange
    split_ifs
    · rw [hv v Y hY,hv v _ hW,← sum_mul,← sum_mul,sum_sub_distrib,sum_sub_distrib,hm]
      exact congrArg (fun z : ℝ => (_-z)*_) (sum_congr rfl fun a _ => hflat a _ _)
    · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
