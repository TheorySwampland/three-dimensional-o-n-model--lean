module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Limit.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Label.Volume.Limit

/-! For a fixed local matrix, the free-state and sampled vacuum errors
have the same iterated large-box and large-digit limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Filter Matrix MeasureTheory StatisticalMechanics UniqueCFT.Entropy Loop.Time.Light
open scoped Topology
open NonGaussian (betaChi)
open Plane (block layer sample)
open Plane.Bridge (Config)

local notation "Pattern" => UniqueCFT.Entropy.Pattern
local notation "volumes" => Filter.curry (atTop : Filter ℕ) (atTop : Filter ℕ)
local notation "bits" => (fun i : ℕ × ℕ => block (Prod.snd i) (layer (Prod.fst i)))

private theorem volumes_exhaust : Tendsto bits volumes atTop := by
  refine tendsto_atTop.mpr fun F => eventually_curry_iff.mpr ?_
  filter_upwards [Plane.Limit.eventually_layer (F.image Prod.fst)] with n hn
  change ∀ᶠ m in atTop, ∀ i ∈ F, i ∈ block m (layer n)
  refine (eventually_all_finset F).mpr fun i hi => ?_
  exact (eventually_gt_atTop i.2).mono fun _ hm =>
    Plane.mem_block.mpr ⟨hn (Finset.mem_image_of_mem Prod.fst hi),hm⟩

variable {F : Finset Plane.Bit} {ν : ProbabilityMeasure Config}

theorem residual_tendsto_free (ν : ProbabilityMeasure Config)
    (X : Matrix (Pattern F) (Pattern F) ℂ) :
    Tendsto (fun i => residualRead X (reduction (Plane.data ν) F (bits i \ F)))
      volumes (𝓝 (residualRead X (localState (Plane.data ν) F))) :=
  ((residualRead X).continuous.tendsto _).comp
    ((tendsto_reduction (Plane.data ν) F).comp volumes_exhaust)

theorem residual_tendsto_sampled (hν : IsFreeBoundaryState betaChi ν)
    (X : Matrix (Pattern F) (Pattern F) ℂ) :
    Tendsto (fun i => residualRead X (reduction (Plane.data (sample i.1)) F (bits i \ F)))
      volumes (𝓝 (residualRead X (localState (Plane.data ν) F))) := by
  refine ((residualRead X).continuous.tendsto _).comp ?_
  refine tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => ?_
  refine tendsto_nhds.mpr fun O hO hmem => eventually_curry_iff.mpr ?_
  filter_upwards [(Plane.Bridge.entry_limit hν x y).eventually (hO.mem_nhds hmem)] with n hn
  exact (Label.Volume.fixed_entry n x y).eventually (hO.mem_nhds hn)

theorem vacuumAt_residual_sampled_compare (hν : IsFreeBoundaryState betaChi ν)
    (X : Matrix (Pattern F) (Pattern F) ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ hF : F ⊆ block m (layer n),
      ‖vacuumAt (sample n) _ - Wave.onRegion hF X (vacuumAt (sample n) _)‖ ^ 2 ≤
        ‖vacuumAt ν _ - Wave.onRegion hF X (vacuumAt ν _)‖ ^ 2 + ε := by
  have h := (residual_tendsto_sampled hν X).sub (residual_tendsto_free ν X)
  rw [sub_self] at h
  have hh := eventually_curry_iff.mp (h.eventually_lt_const hε)
  filter_upwards [hh] with n hn
  filter_upwards [hn] with m hm
  intro hF
  rw [vacuumAt_residual_sq,vacuumAt_residual_sq]
  simpa only [add_comm ε] using (sub_lt_iff_lt_add.mp hm).le

theorem vacuumAt_residual_sampled_le (hν : IsFreeBoundaryState betaChi ν)
    (X : Matrix (Pattern F) (Pattern F) ℂ) {d ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ hF : F ⊆ block m (layer n),
      ‖vacuumAt ν _ - Wave.onRegion hF X (vacuumAt ν _)‖ ^ 2 ≤ d) :
    ∀ᶠ n in atTop, ∀ᶠ m in atTop, ∀ hF : F ⊆ block m (layer n),
      ‖vacuumAt (sample n) _ - Wave.onRegion hF X (vacuumAt (sample n) _)‖ ^ 2 ≤ d + ε := by
  filter_upwards [h,vacuumAt_residual_sampled_compare hν X hε] with n hn hc
  filter_upwards [hn,hc] with m hm hm'
  exact fun hF => (hm' hF).trans (add_le_add (hm hF) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
