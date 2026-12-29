module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Second
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Lattice

/-! Readings of already pinned spins do not change a prediction. They can be
arbitrarily precise. Only the remaining readings enter the bound for one spin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph)
open NonGaussian.Bridge.Prediction (coord coord_cont continuous_splice)
open Thermal.Dose (arm)
open Window.Bridge (Channel hidden)
open Window.Bridge.Joined (both)
open Window.Prediction (Profile)

section

variable {Ω K L : Type} [MeasurableSpace Ω] [Fintype K] [Fintype L]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {U : Ω → K → ℝ} {V : Ω → L → ℝ} {u : K → ℝ}

theorem post_const (hc : ∀ ω, U ω = u) (y : K → ℝ) : Heat.post μ U 1 y = μ := by
  have hd : Heat.density μ U 1 y = Heat.pdf 1 u y := by
    simp only [Heat.density,hc,integral_const,probReal_univ,one_smul]
  unfold Heat.post
  rw [hd]
  simp only [hc,div_self (Heat.pdf_pos one_pos u y).ne',ENNReal.ofReal_one]
  exact withDensity_one

theorem moment_const (hu : Measurable U) (hv : Measurable V) (hc : ∀ ω, U ω = u)
    {X : Ω → ℝ} {M : ℝ} (hX : Window.Prediction.Test X M) (p : ℕ) :
    Window.Prediction.moment μ (both U V) X p = Window.Prediction.moment μ V X p := by
  have hb := Window.Bridge.Joined.measurable_both hu hv
  have ht := (hX.forecast μ hb).abs.pow p
  have h := Window.Bridge.Joined.average μ hu hv
    (F := fun w => |Window.Prediction.mean μ (both U V) X w| ^ p) ⟨ht.meas,_,ht.bound⟩
  have he (y : K → ℝ) (z : L → ℝ) : Window.Prediction.mean μ (both U V) X (Sum.elim y z) =
      Window.Prediction.mean μ V X z := by
    unfold Window.Prediction.mean
    rw [← Window.Bridge.Joined.successive μ hu hv y z X,post_const μ hc]
  unfold Window.Prediction.moment
  rw [← h]
  have := Heat.probability_observed μ hu 1
  simp only [he,post_const μ hc,integral_const,probReal_univ,one_smul]

end

variable {Λ : Finset Site} {C ν : ℝ} {G : ℕ → ℝ} {n : ℕ} {a : ↥Λ} {D : Finset ↥Λ}
    {K L : Type} [Fintype K] [Fintype L]

theorem prediction_test (i : Fin 2) (a : ↥Λ) (D : Finset ↥Λ) (ξ : Pattern 2 Λ) :
    Window.Prediction.Test (fun η => coord i a (splice D η ξ)) 1 :=
  ⟨((coord_cont i a).comp ((continuous_splice D).comp
    (continuous_id.prodMk continuous_const))).measurable,fun _ => Channel.coord_bound ..⟩

/-- A table read entirely at pinned sites is dropped from a prediction. -/
theorem drop (A : Channel ↥Λ K) (B : Channel ↥Λ L) (hA : ∀ k, A.atSite k ∈ D)
    (ξ : Pattern 2 Λ) (i : Fin 2) (a : ↥Λ) (p : ℕ) :
    Window.Prediction.moment (hidden (freeGraph betaChi_pos.le Λ) D ξ).toMeasure
        ((A.join B).input D ξ) (fun η => coord i a (splice D η ξ)) p =
      Window.Prediction.moment (hidden (freeGraph betaChi_pos.le Λ) D ξ).toMeasure
        (B.input D ξ) (fun η => coord i a (splice D η ξ)) p := by
  rw [A.join_input]
  refine moment_const _ (A.input_cont D ξ).measurable (B.input_cont D ξ).measurable
    (u := A.signal ξ) (fun η => ?_) (prediction_test i a D ξ) p
  funext k
  simp only [Channel.input,Channel.signal,coord,splice,ite_eq_left (hA k)]

/-- One spin in an unpinned cube with moderate readings. -/
theorem single (h : Profile G C ν) (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ K) (hn : move a.val (box (n+1)) ⊆ Λ)
    (hD : ∀ y ∈ D, y.val ∉ move a.val (box n)) (hA : ∀ k, 0 ≤ A.amp k)
    (hp : ∀ z, A.price z ≤ Profile.precision G C ν n) (i : Fin 2) :
    A.estimate (freeGraph betaChi_pos.le Λ) D (coord i a) 16 ≤ (4 * C * G n)^16 := by
  refine A.estimate_bound _ _ (by decide : Even 16) (coord_cont i a)
    (Channel.coord_bound i a) fun ξ => ?_
  exact Window.Prediction.single ⟨betaChi_pos.le,le_rfl⟩ h ha A D ξ hn hD hA hp i

/-- The same bound with two further tables of arbitrary precision at pinned sites. -/
theorem single_drop {K' : Type} [Fintype K'] (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ K) (B : Channel ↥Λ K') (E : Channel ↥Λ L)
    (hA : ∀ k, A.atSite k ∈ D) (hB : ∀ k, B.atSite k ∈ D)
    (hn : move a.val (box (n+1)) ⊆ Λ)
    (hD : ∀ y ∈ D, y.val ∉ move a.val (box n)) (hE : ∀ k, 0 ≤ E.amp k)
    (hp : ∀ z, E.price z ≤ Profile.precision G C ν n) (i : Fin 2) :
    (A.join (B.join E)).estimate (freeGraph betaChi_pos.le Λ) D (coord i a) 16 ≤
      (4 * C * G n)^16 := by
  refine Channel.estimate_bound _ _ _ (by decide : Even 16) (coord_cont i a)
    (Channel.coord_bound i a) fun ξ => ?_
  rw [drop A (B.join E) hA,drop B E hB]
  exact Window.Prediction.single ⟨betaChi_pos.le,le_rfl⟩ h ha E D ξ hn hD hE hp i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner
end
