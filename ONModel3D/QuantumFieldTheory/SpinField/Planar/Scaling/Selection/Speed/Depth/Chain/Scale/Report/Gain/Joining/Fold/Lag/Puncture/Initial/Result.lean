module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Initial.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Depth

/-! Choose the lower thresholds and all strong bounds before requesting an arbitrary precision for the two near-hole predictions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial

open Critical Filter Finset Real Reference TreeJet NonGaussian
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m : ℕ}
    {K : Channel (width m) A} {ν : State}
    {β : Group3 →* Equiv.Perm A} {mark : Fin 2 → A → ℝ}

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
theorem prepared (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hmark : Expense.Marked β mark) :
    ∃ N₀ ≥ 2, ∀ N ≥ N₀, ∀ c ≥ (1:ℕ), ∀ P ≥ 4*N+10,
      ∀ B ≥ TreeJet.Layout.budget m N, ∀ k : ℕ, ∀ θ > (0:ℝ), ∀ ε > (0:ℝ),
      ∀ τ ∈ Set.Ioc (0:ℝ) (ε/4), ∀ M ≥ (1:ℝ), ∀ H ≥ (1:ℝ),
      ∀ {ρ : ℝ} (w : Expense.Price ν m ρ), 4*ρ*c ≤ ε/2 →
        Prepared hν w hc β mark N c P B k θ τ ε M H := by
  obtain ⟨D,n₀,_,ht⟩ := Relay.Epoch.Fixed.resolution hν
  obtain ⟨R,hR,hpin⟩ := Thermal.Exclusion.Wall.Prediction.pin Current.bounded_twist
  obtain ⟨Z,hZ₀,hm⟩ := Expense.marker_bound mark
  have hZ := zero_le_one.trans hZ₀
  refine ⟨max 2 D,le_max_left ..,?_⟩
  intro N hN c hc' P hP B _ k θ hθ ε he τ hτ M hM H hH ρ w hρ
  have hM' := zero_le_one.trans hM
  have hH' := zero_le_one.trans hH
  obtain ⟨G,hG,hpaid⟩ := payments w hc' hM' hH' he hτ.1 hτ.2 hρ P Z R
  have hj : Tendsto (fun j : ℕ => c*j) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n] with j h
    exact h.trans (Nat.le_mul_of_pos_left _ hc')
  refine ⟨max 1 n₀,le_max_left ..,G,hG,?_⟩
  intro μ hμ
  filter_upwards [eventually_ge_atTop 8,Merge.thick m hc' hP,
    hj.eventually (ht N ((le_max_right ..).trans hN)),hj.eventually (late w N Z),hpaid]
    with j hj hthick ht hl hp L hL π₀ hcov hre hpass Q hq hs hstable
  have hn : n₀ ≤ width L := ((le_max_right ..).trans hL).trans (by unfold width; omega)
  intro X _ _ U s x q d ha V hV z v hd hv hz hi h
  exact hs.initial hstable hp hl hμ hc' hj hP hthick hM' hH' hθ hZ hm hmark hR hpin
    hcov hre hq hpass ht hn ha hV hd hv hz hi h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Initial
end
