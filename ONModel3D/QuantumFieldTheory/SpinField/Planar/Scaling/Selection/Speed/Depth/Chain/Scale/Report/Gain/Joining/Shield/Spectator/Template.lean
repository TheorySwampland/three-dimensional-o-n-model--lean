module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Words

/-! Treat the two finite families of the actual short program simultaneously. Their coefficients retain the wall-specific factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator

open Critical NonGaussian MeasureTheory Filter StatisticalMechanics
open NonGaussian.Threshold (axial axial_pos axial_antitone boxDensity boxSum_mono)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth growth_of_contact)
open Equator.Rigid (axialUnit axialUnit_exact)
open Stress.Fixed
open Stress.Fixed.Construction.Visible.Endpoint (face face_bound face_depends face_continuous hole)
open Thermal.Dose (arm)
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {b : Spacing}
    {α C L H : ℝ} {q m : ℕ}

open Stress.Fixed.Construction.ContactGrid (spinWord)
open QFTInfra.Foundation (Point)
open Speed.Depth.Radial.Magnetic.Word
variable {P D : Set Site} {F : Observable} {K : ℝ} {n : ℕ}

open Network.Eliminate (Label sampleMesh)
open Network.Eliminate.Sample (innerWord outerWord innerWord_apply sites outsideSites)
open Stress (position)
open Collision (cell)
open Stress.Insertion.Radial (Word)
variable {R : Spacing} {u v : ℝ} {a : ℕ → Spacing}

variable (hν : IsFreeBoundaryState betaChi ν) {Δ : ℝ}

open Network.Eliminate.Sample (Exterior)
open Short (gain weighted)
variable {κ : Type} {τ : Spacing}

theorem inside_template (R : Spacing) (hv : v < R.val) (hτ : τ.val ≤ 1) (Δ : ℝ)
    (c : κ → Label u v →₀ ℝ) (i : κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      Local ν (box k) (Short.inner hν R τ Δ c k i).val C := by
  obtain ⟨C,hC,hh⟩ := combination (ν := ν) (fun k => box k)
    (fun w k => (innerWord hν (sampleMesh R k) k w.val).val)
    (inner_word hν R hv) (c i)
    (fun k w => weighted (Short.gain hν τ Δ (sampleMesh R k)) (c i) w)
    (fun w => |c i w| * ((τ.val^Δ)⁻¹)^w.val.length)
    (fun k w => weighted_price hν hτ Δ (sampleMesh R k) (c i) w)
  refine ⟨C,hC,hh.mono fun k hk => ?_⟩
  simpa only [Short.inner,Short.input,Network.Eliminate.Sample.inner,Submodule.coe_sum,
    Submodule.coe_smul_of_tower] using! hk

theorem outside_template (R : Spacing) (hr : R.val < 1/2) (hτ : τ.val ≤ 1) (Δ : ℝ)
    (c : κ → Exterior →₀ ℝ) (i : κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop,
      Local ν (box k : Set Site)ᶜ (Short.outer hν R τ Δ c k i).val C := by
  obtain ⟨C,hC,hh⟩ := combination (ν := ν) (fun k => (box k : Set Site)ᶜ)
    (fun w k => (outerWord hν (sampleMesh R k) Δ w.val).val)
    (fun w => outer_word hν R hr w.val Δ) (c i)
    (fun k w => weighted (Short.gain hν τ Δ (sampleMesh R k)) (c i) w)
    (fun w => |c i w| * ((τ.val^Δ)⁻¹)^w.val.length)
    (fun k w => weighted_price hν hτ Δ (sampleMesh R k) (c i) w)
  refine ⟨C,hC,hh.mono fun k hk => ?_⟩
  have he : (Short.outer hν R τ Δ c k i).val =
      ∑ w : (c i).support, weighted (Short.gain hν τ Δ (sampleMesh R k)) (c i) w.val •
        (outerWord hν (sampleMesh R k) Δ w.val.val).val := by
    funext σ
    rw [Short.outer,Short.output,Network.Eliminate.Sample.outer_apply,Finset.sum_apply]
    rfl
  exact he.symm ▸ hk

open Network.Eliminate (low)
open Network.Eliminate.Wall (channel)
open scoped Ring

theorem templates [Fintype κ] (R : Spacing) (hv : v < R.val) (hr : R.val < 1/2) (hτ : τ.val ≤ 1)
    (Δ : ℝ) {Q : FieldLaw 2} {d : ℝ} [FiniteDimensional ℝ (low Q Δ d)]
    (e : OrthonormalBasis κ ℝ (low Q Δ d))
    (c : κ → Label u v →₀ ℝ) (g : κ → Exterior →₀ ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ k in atTop,
      ‖(channel e ν (Short.inner hν R τ Δ c k) (Short.outer hν R τ Δ g k))⁻¹ʳ‖ ≤ 2 →
      Treated ν e (Short.inner hν R τ Δ c k) (Short.outer hν R τ Δ g k) L := by
  choose C hC hi using inside_template hν R hv hτ Δ c
  choose D hD ho using outside_template hν R hr hτ Δ g
  have hc := Finset.sum_nonneg (s := Finset.univ) fun i _ => hC i
  have hd := Finset.sum_nonneg (s := Finset.univ) fun i _ => hD i
  refine ⟨(∑ i, C i) + ∑ i, D i,add_nonneg hc hd,?_⟩
  filter_upwards [eventually_all.mpr hi,eventually_all.mpr ho] with k hk ht h
  exact ⟨fun i => (hk i).mono Set.Subset.rfl ((Finset.single_le_sum (fun j _ => hC j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right hd)),
    fun j => (ht j).mono Set.Subset.rfl ((Finset.single_le_sum (fun i _ => hD i)
      (Finset.mem_univ j)).trans (le_add_of_nonneg_left hc)),h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator
end
