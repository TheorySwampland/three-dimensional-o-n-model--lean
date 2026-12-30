module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Toll
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History

/-! For each realized history, apply the good-input prior comparison to
the two actual wall posteriors, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Trial Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open UniqueCFT.Entropy
open scoped Real

variable {Q : Finset Site} {j : Magnetic.Tag} {E : Set Magnetic.Sample} {a C : ℝ}

variable (β) in
/-- The prior comparison on the selected inputs uses the actual
posterior channels for this history, including all Gaussian reports. -/
def Compares (ν : Channel.State) (X : ℝ) (U L Z Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (j : Magnetic.Tag) (E : Set Magnetic.Sample) (a : ℝ)
    (p : Magnetic.Sample) : Prop :=
  ∀ u v : Prior ((reference 2 Z).restrict (good E Z p)),
    let k := inner β ν X U L Z Q D A p
    let m := trialResponse β ν X U L Z D A j p
    divergence (reference 2 Q) (u.out k) (v.out k) ≤
      (1 - a) * bitCost (u.mean m) (v.mean m) +
        a * divergence ((reference 2 Z).restrict (good E Z p)) u.d v.d

variable (β) in
def angleFee (ν : Channel.State) (X : ℝ) (U L P Q : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :=
  divergence (reference 2 Q) (Magnetic.nextDensity β ν X U (L ∪ P) D A p Q)
    (Magnetic.nextDensity β ν X U L D A p Q)

variable (β) in
def trialFee (ν : Channel.State) (X : ℝ) (U L P : Finset Site)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (j : Magnetic.Tag) (p : Magnetic.Sample) :=
  bitCost (Magnetic.prediction β ν X U (L ∪ P) D A p j) (Magnetic.prediction β ν X U L D A p j)

namespace Frame
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Frame

variable (s : Frame β ν U P L Z D A) (w : Screen U P Z A)

theorem row (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares β ν X U L Z Q D A j E a p) :
    ∀ᵐ p ∂Magnetic.law ν X A, angleFee β ν X U L P Q D A p ≤
      (1 - a) * trialFee β ν X U L P D A j p +
        a * angleFee β ν X U L P Z D A p + s.overhead E X p := by
  have hz : Disjoint Z Q :=
    (subset_sdiff.mp hq).2.symm.mono_left (subset_union_right.trans subset_union_left)
  have hu : Q ⊆ U \ (L ∪ Z) := hq.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  filter_upwards [hg, s.inner_out w X hq hi, s.trial_mean w X hj hn] with p h hp hm
  let k := inner β ν X U L Z Q D A p
  let m := trialResponse β ν X U L Z D A j p
  have hk : Continuous k.uncurry := Magnetic.continuous_nextDensity ..
  have hk' : ∀ z x, 0 < k z x := fun _ _ => Magnetic.nextDensity_pos ..
  have ht : ∀ z, (∫ x, k z x ∂reference 2 Q) = 1 :=
    fun z => Magnetic.nextDensity_mass ν X U (L ∪ Z) D A (Magnetic.fill Z (p,z)) hu
  have hc : ∀ i, Continuous fun z => m z i := fun _ => Magnetic.continuous_prediction ..
  have hd : ∀ z i, |m z i| ≤ 1 / 4 := fun _ _ => Magnetic.prediction_bound ..
  have hr := (s.after.prior X p).unflag (s.before.prior X p) hk hk' ht hc hd ha hb
    (e.measurable_good p) (fun h₀ => h ((s.after.prior X p).given h₀)
      ((s.before.prior X p).given h₀))
  unfold k m at hr
  rw [hp, hm, s.before.inner_out X hz p, s.before.trial_mean X j p] at hr
  unfold overhead
  dsimp only
  simp only [← add_assoc]
  exact hr

end Frame

end

section

variable {β : ℝ}

open MeasureTheory StatisticalMechanics Finset

open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Magnetic.Tag} {X : ℝ}

open Magnetic (Entry Inside old labels)
open UniqueCFT.Entropy
open scoped Real

variable {Q : Finset Site} {j : Magnetic.Tag} {E : Set Magnetic.Sample} {a C : ℝ}

namespace Frame
open Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Frame

variable (s : Frame β ν U P L Z D A) (w : Screen U P Z A)

include s

/-- Replace the fresh true window by the actual two-sign trial or
the true parent wall. The coefficients can be chosen before sampling
the answers. The exceptional term uses only the unconditional probability
of rejection and the initial field budget. -/
theorem compare (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares β ν X U L Z Q D A j E a p)
    {d : ℝ} (hcost : Integrable (s.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.overhead E X p ∂Magnetic.law ν X A) ≤ d) :
    Comparison (Magnetic.H ν X) (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
      (Magnetic.old (truth Q)) (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      d := by
  have hq' : Q ⊆ U \ (L ∪ P) :=
    hq.trans (sdiff_subset_sdiff (Subset.refl _) (union_subset_union subset_union_left (Subset.refl _)))
  obtain ⟨if₀, h₀⟩ := Magnetic.cmi_divergence s.before.window X s.target s.history
    s.before.white s.before.trial hq'
  obtain ⟨if₁,h₁⟩ := Magnetic.cmi_bitCost s.before.window X s.target s.history
    s.before.white s.before.trial (hj.trans w.cover) hn
  obtain ⟨if₂,h₂⟩ := Magnetic.cmi_divergence s.before.window X s.target s.history
    s.before.white s.before.trial s.after.next
  obtain ⟨if₃, h₃⟩ := hcost
  have i₁ : Integrable (fun p => (1 - a) * trialFee β ν X U L P D A j p)
      (Magnetic.law ν X A) := if₁.const_mul _
  have i₂ : Integrable (fun p => a * angleFee β ν X U L P Z D A p) (Magnetic.law ν X A) :=
    if₂.const_mul _
  have i₁₂ : Integrable (fun p => (1 - a) * trialFee β ν X U L P D A j p +
      a * angleFee β ν X U L P Z D A p) (Magnetic.law ν X A) := i₁.add i₂
  have hu := integral_mono_ae if₀ (i₁₂.add if₃) (s.row w e ha hb hq hi hj hn hg)
  simp only [Pi.add_apply] at hu
  rw [integral_add i₁₂ if₃, integral_add i₁ i₂,
    integral_const_mul (1 - a), integral_const_mul a] at hu
  rw [Comparison,h₀,h₁,h₂]
  exact hu.trans (add_le_add_right h₃ _)

end Frame

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Trial.Substitute
end
