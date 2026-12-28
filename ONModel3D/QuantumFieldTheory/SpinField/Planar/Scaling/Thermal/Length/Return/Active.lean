module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Ratio.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arm.Passage

/-! Free-state order, reflection and labelled exchange on the entire
positive subcritical interval, including its right endpoint. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Dipole NonGaussian.Bridge.Arm
open Collision (State)
open QFTInfra.LatticeMaximalCorrelation (Normal)

def Active (ν : State) : Prop :=
  ∃ β ∈ Set.Ioc 0 betaChi, ν = XY.freeState β

namespace Active
variable {ν : State}

theorem of_mem {β : ℝ} (hb : β ∈ Set.Ioc 0 betaChi) : Active (XY.freeState β) := ⟨β,hb,rfl⟩

theorem band (β : Band) : Active (XY.freeState β) := of_mem (in_band β.property)

theorem regular (hν : Active ν) : Critical.Drop.Regular ν := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact free_regular hb

theorem twoPoint_nonneg (hν : Active ν) (x : Site) : 0 ≤ twoPoint ν x := hν.regular.nonneg x

theorem twoPoint_neg (hν : Active ν) (x : Site) : twoPoint ν (-x) = twoPoint ν x :=
  spinTwoPoint_neg hν.regular.reflection.stationary x

theorem axial_nonneg (hν : Active ν) (r : ℕ) : 0 ≤ Threshold.axial ν r := hν.twoPoint_nonneg _

theorem axial_pos (hν : Active ν) (r : ℕ) : 0 < Threshold.axial ν r := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact free_axial_pos hb.1 r

theorem axial_eq (hν : Active ν) (i : Fin 3) (r : ℕ) :
    twoPoint ν (Pi.single i (r : ℤ)) = Threshold.axial ν r := hν.regular.axial_eq i r

theorem magnetic_order (hν : Active ν) : Charge.HasMirrorOrder (twoPoint ν) := by
  obtain ⟨β,hb,rfl⟩ := hν
  rw [← funext (Charge.harmonic_one (XY.freeState β))]
  exact
    Charge.harmonic_mirrorOrder hb.1.le (XY.freeState_free hb.1.le) (.inl rfl)

theorem kernel_order (hν : Active ν) : Charge.HasMirrorOrder (Charge.kernel ν) := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact Ratio.kernel_order hb.1.le

theorem kernel_pos (hν : Active ν) (x : Site) : 0 < Charge.kernel ν x := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact Ratio.kernel_pos hb.1 x

theorem amplitude_pos (hν : Active ν) (r : ℕ) : 0 < Qualification.amplitude ν r :=
  Real.sqrt_pos.mpr (hν.kernel_pos _)

theorem amplitude_antitone (hν : Active ν) : Antitone (Qualification.amplitude ν) :=
  fun _ _ h => Real.sqrt_le_sqrt (hν.kernel_order.antitone h)

theorem H_nonneg (hν : Active ν) (x u v : Site) :
    0 ≤ Collision.Fusion.Estimate.H ν x u v := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact Bridge.fourPoint_nonneg hb.1.le x x u v
theorem corr_nonneg (hν : Active ν) (p : XY.Charge Site) :
    0 ≤ corr ν p := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact (local_charge p).nonneg hb.1.le

/-- Conjugation orders the sites as in the displacement `x - y`. -/
theorem corr_dipole (hν : Active ν) (x y : Site) :
    corr ν (XY.evaluation x / XY.evaluation y) = twoPoint ν (x-y) := by
  obtain ⟨β,hb,rfl⟩ := hν
  rw [← corr_inv, inv_div]
  exact freeState_dipole hb.1.le y x

/-- Both orientations of the second charge enter the Ginibre lower bound. -/
theorem corr_ginibre (hν : Active ν) (p q : XY.Charge Site) :
    2 * corr ν p * corr ν q ≤ corr ν (p*q) + corr ν (p/q) := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact freeState_ginibre hb.1.le (local_charge p) (local_charge q)

/-- Exchange a positive leg at `a` with a labelled negative leg. -/
theorem corr_leg (hν : Active ν) (p r : XY.Charge Site)
    (a : Site) (L T : List Site) (h : p / r = XY.evaluation a * labels L / labels T) :
    corr ν p * corr ν r ≤ legSum T (fun c =>
      corr ν (p * XY.evaluation c / XY.evaluation a) *
        corr ν (r * XY.evaluation a / XY.evaluation c)) := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact freeState_leg hb.1.le (local_charge p) (local_charge r) a L T h

/-- A strictly positive excess in the first cluster forces a crossing. -/
theorem corr_crossing (hν : Active ν) (p r : XY.Charge Site)
    (P N R S : List Site) (h : p / r = clusters P N R S) (hn : N.length < P.length) :
    corr ν p * corr ν r ≤ legSum P (fun a => legSum R (fun c =>
      corr ν (p * XY.evaluation c / XY.evaluation a) *
        corr ν (r * XY.evaluation a / XY.evaluation c))) := by
  obtain ⟨β,hb,rfl⟩ := hν
  exact freeState_crossing hb.1.le (local_charge p) (local_charge r) P N R S h hn


variable {A B : Set Site} {F G : SpinConfiguration 2 → ℂ} {k j : ℤ}

private theorem mirrorPair_nonneg (hν : Active ν) (i : Fin 3)
    (hA : A.Finite) (hAs : A ⊆ {x | 2 * x i ≤ k} ∨ A ⊆ {x | k ≤ 2 * x i})
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) :
    0 ≤ mirrorPair ν i k F :=
  Reflection.complex_nonneg hν.regular.reflection (Normal.axis i) hA hAs hF hFl

theorem mirrorPair_nonneg_left (hν : Active ν) (i : Fin 3)
    (hA : A.Finite) (hAs : A ⊆ {x | 2 * x i ≤ k}) (hF : Continuous F)
    (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ) : 0 ≤ mirrorPair ν i k F :=
  mirrorPair_nonneg hν i hA (.inl hAs) hF hFl

theorem mirrorPair_nonneg_right (hν : Active ν) (i : Fin 3)
    (hB : B.Finite) (hBs : B ⊆ {x | j ≤ 2 * x i}) (hG : Continuous G)
    (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) : 0 ≤ mirrorPair ν i j G :=
  mirrorPair_nonneg hν i hB (.inr hBs) hG hGl

/-- Two-plane reflection Cauchy–Schwarz, with each observable paired
across its own near plane. No centering or strict separation is required. -/
theorem reflection_sq_le (hν : Active ν) (i : Fin 3) {k j : ℤ}
    (hk : k ≤ j) {A B : Set Site} {F G : SpinConfiguration 2 → ℂ}
    (hA : A.Finite) (hAs : A ⊆ {x | 2 * x i ≤ k})
    (hB : B.Finite) (hBs : B ⊆ {x | j ≤ 2 * x i})
    (hF : Continuous F) (hFl : ∀ σ τ, Set.EqOn σ τ A → F σ = F τ)
    (hG : Continuous G) (hGl : ∀ σ τ, Set.EqOn σ τ B → G σ = G τ) :
    realPair ν F G ^ 2 ≤ mirrorPair ν i k F * mirrorPair ν i j G :=
  Reflection.complex_sq_le hν.regular.reflection (Normal.axis i) hk hA hAs hB hBs
    hF hFl hG hGl

end Active
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
