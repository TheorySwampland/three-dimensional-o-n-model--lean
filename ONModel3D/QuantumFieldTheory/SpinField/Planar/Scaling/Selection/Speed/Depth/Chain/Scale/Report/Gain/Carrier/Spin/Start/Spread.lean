module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Stage
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The private change of new walls moves with the spins, so it may start
a new evolution. This is used for the functions which are removed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory Reference
open Critical Stress.Fixed Meet
open NonGaussian (betaChi)
open Recovery.Letter.Restart.Symmetry (Group3 site site_box)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "θ" => StatisticalMechanics.shift (N := 2)

variable {B : Type} [Fintype B] {ν : ProbabilityMeasure Ω} {ℓ r t m : ℕ}
    {P : Recovery.Letter.Sensor B 0 ℓ} {Y : Ω → ℝ} {c : Law B} {β : Group3 →* Equiv.Perm B}

theorem spread_continuous (hν : IsFreeBoundaryState betaChi ν)
    (hc : ∀ i b, Continuous fun σ => ((reader P).read σ i).mass b) (hY : Y ∈ Even ν) (D : Finset Site)
    (b : B) : Continuous fun σ => spreadChange (reader P) c ℓ r D Y σ b := by
  have hW := Even.wall hν hY r
  refine continuous_const.mul (continuous_finsetSum _ fun v _ => ?_)
  unfold shiftChange
  split_ifs
  · exact ((hc 0 b).sub continuous_const).mul ((hY.2.comp (StatisticalMechanics.continuous_shift v)).sub
      (hW.2.comp (StatisticalMechanics.continuous_shift v)))
  · exact continuous_const

theorem spread_support (hr₀ : 1 ≤ r) (hr : r ≤ ℓ) (hY : Measurable Y)
    (hs : DependsOn Y (box r : Set Site)) (D : Finset Site) (b : B) :
    DependsOn (fun σ => spreadChange (reader P) c ℓ r D Y σ b) (box ℓ : Set Site) := by
  have hWs : DependsOn (fromWall r Y) (box r : Set Site) := wall_support hY hs hr₀ le_rfl
  intro σ τ e
  refine congrArg ((_:ℝ)⁻¹*·) (sum_congr rfl fun v _ => ?_)
  unfold shiftChange
  split_ifs with hv
  · have hin : ∀ x ∈ StatisticalMechanics.move v (box r), σ x = τ x := by
      intro x hx
      refine e x (mem_box_norm.mpr ?_)
      have h₁ := (Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box v x r).mp hx
      have h₂ := mem_box_norm.mp hv
      rw [Nat.cast_sub hr] at h₂
      have h₃ : ‖x‖ ≤ ‖x-v‖+‖v‖ := by simpa using norm_add_le (x-v) v
      linarith only [h₁,h₂,h₃]
    have h₁ : ((reader P).read σ 0).mass b = ((reader P).read τ 0).mass b := by
      refine P.support 0 b fun x hx => e x ?_
      simpa [Stress.Fixed.Construction.Mesh.Root.Block.tile,
        Stress.Fixed.Construction.Mesh.Root.Block.center,
        Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,mem_box_norm] using hx
    rw [h₁,show Y (θ v σ) = Y (θ v τ) from shift_dependsOn hs v hin,
      show fromWall r Y (θ v σ) = fromWall r Y (θ v τ) from shift_dependsOn hWs v hin]
  · rfl

theorem spread_covariant (hν : IsFreeBoundaryState betaChi ν) (hU : Covariant β (reader P))
    (hc : ∀ a b, c.mass (β a b) = c.mass b) (hY : Y ∈ Even ν) (a : Group3) (σ : Ω) (b : B) :
    spreadChange (reader P) c ℓ r (grid t m) Y (turn a σ) (β a b) =
      spreadChange (reader P) c ℓ r (grid t m) Y σ b := by
  have hW := Even.wall hν hY r
  have hzero : site a.1 0 = 0 := by
    have := site_smul' a.1 0 0
    rwa [zero_smul,zero_smul] at this
  have hread : ((reader P).read (turn a σ) 0).mass (β a b) = ((reader P).read σ 0).mass b := by
    have := hU a σ 0 b
    rwa [hzero] at this
  have hval (Z : Ω → ℝ) (hZ : Z ∈ Even ν) (v : Site) : Z (θ v (turn a σ)) = Z (θ (site a.1⁻¹ v) σ) := by
    rw [turn_shift,hZ.1.1]
  refine congrArg ((_:ℝ)⁻¹*·) (sum_bij (fun v _ => site a.1⁻¹ v) (fun v hv => ?_)
    (fun v _ w _ h => (site a.1⁻¹).injective h) (fun v hv => ⟨site a.1 v,?_,site_inverse' _ _⟩)
    fun v _ => ?_)
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    rw [site_smul']
    exact mem_image_of_mem _ ((site_box _ _ _).mp he)
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    rw [site_smul']
    exact mem_image_of_mem _ ((site_box _ _ _).mp he)
  · unfold shiftChange
    by_cases hv : v ∈ box (ℓ-r)
    · rw [ite_eq_left hv,ite_eq_left ((site_box a.1⁻¹ _ _).mp hv),hread,hc,hval Y hY,hval _ hW]
    · rw [ite_eq_right hv,ite_eq_right (mt (site_box a.1⁻¹ _ _).mpr hv)]

theorem outward_zero {A : Type} [Fintype A] {m : ℕ} (U : Sensor Ω A) (K : Channel (width m) A)
    (T : Site → Ω → Ω) (σ : Ω) (a : A) : outward U K T (fun _ _ => 0) σ a = 0 := by
  unfold outward
  simp only [mul_zero,zero_mul,sum_const_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
